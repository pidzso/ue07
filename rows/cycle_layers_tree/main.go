// Cycle, narcissistic single-peaked profiles on the axis 1 < ... < n, without a solver:
// a decision tree over the comparisons that matter.
//
// usage: go run . tree N0 N1 [K]
// for N = N0, ..., N1: does every profile have a stable cyclic order made of layers of
// sizes 1, 2, 3? With K (control) only the orders whose first layer has size K
//
// usage: go run . mixed N0 N1
// the same for N = N0, ..., N1, but every branch first gets the cyclic order of
// Section 4; only branches in which some pair can block in it go to the tree
//
// usage: go run . construction N [notail | norule2]
// all branches of the construction of Section 4; with a third argument (control) a part
// of the construction is switched off, and the run stops at the third profile with a block
package main

import (
	"fmt"
	"os"
	"strconv"
)

// Partial knowledge of a profile. For the agent x and its left neighbour at distance a on
// the axis let c be the number of agents on the right of x that x prefers to it. Then
// lo[a] <= c <= hi[a], and c does not fall when a grows.
const size = 24

type side struct{ lo, hi [size]int8 }
type partial struct {
	n int
	s [size]side
}

func unknown(n int) *partial {
	p := &partial{n: n}
	for x := 1; x <= n; x++ {
		for a := 1; a < x; a++ {
			p.s[x].hi[a] = int8(n - x)
		}
	}
	return p
}

// ask: does x prefer u to v? 1 yes, 0 no, -1 not known
func ask(s *side, x, u, v int) int {
	if u == v || u == x || v == x {
		panic("not a comparison")
	}
	if (u < x) == (v < x) { // the same side: the nearer one is better
		if (u > v) == (u < x) {
			return 1
		}
		return 0
	}
	if u > x {
		if r := ask(s, x, v, u); r >= 0 {
			return 1 - r
		}
		return -1
	}
	a, b := x-u, v-x
	if int(s.hi[a]) < b {
		return 1
	}
	if int(s.lo[a]) >= b {
		return 0
	}
	return -1
}

// learn: x prefers u to v (not known before)
func learn(s *side, x, u, v int) {
	if u < x {
		for c := 1; c <= x-u; c++ {
			s.hi[c] = min(s.hi[c], int8(v-x-1))
		}
	} else {
		for c := x - v; c < x; c++ {
			s.lo[c] = max(s.lo[c], int8(u-x))
		}
	}
}

// canPair: x can like s at least as much as o, and t at least as much as q
func (p *partial) canPair(x, s, o, t, q int) bool {
	k := p.s[x]
	for _, c := range [2][2]int{{s, o}, {t, q}} {
		if c[0] == c[1] {
			continue
		}
		r := ask(&k, x, c[0], c[1])
		if r == 0 {
			return false
		}
		if r < 0 {
			learn(&k, x, c[0], c[1])
		}
	}
	return true
}

// canGain: x can gain when its neighbours o1, o2 are replaced by n1, n2
func (p *partial) canGain(x int, o, n [2]int) bool {
	if o == n || (o[0] == n[1] && o[1] == n[0]) {
		return false
	}
	return p.canPair(x, n[0], o[0], n[1], o[1]) || p.canPair(x, n[1], o[0], n[0], o[1])
}

// around: old and new neighbours of the agent at i when it trades with the agent at j
func around(o []int, i, j int) (old, new [2]int) {
	n := len(o)
	old = [2]int{o[(i+n-1)%n], o[(i+1)%n]}
	for t, k := range [2]int{(j + n - 1) % n, (j + 1) % n} {
		if k == i {
			k = j
		}
		new[t] = o[k]
	}
	return
}

func (p *partial) canBlock(o []int, i, j int) bool {
	a, b := around(o, i, j)
	c, d := around(o, j, i)
	return p.canGain(o[i], a, b) && p.canGain(o[j], c, d)
}

func (p *partial) someBlock(o []int) bool {
	for i := range o {
		for j := i + 1; j < len(o); j++ {
			if p.canBlock(o, i, j) {
				return true
			}
		}
	}
	return false
}

// ---------- a check that uses only rank lists ----------

// complete: a full profile that agrees with p; for an unknown comparison the left agent is
// the better one if left is true. rank[x][y] = place of y in the list of x
func (p *partial) complete(left func() bool) [][]int {
	q := *p
	rank := make([][]int, p.n+1)
	for x := 1; x <= p.n; x++ {
		rank[x] = make([]int, p.n+1)
		l, r := x-1, x+1
		for c := 1; l >= 1 || r <= p.n; c++ {
			takeLeft := r > p.n
			if l >= 1 && r <= p.n {
				a := ask(&q.s[x], x, l, r)
				takeLeft = a == 1
				if a < 0 {
					takeLeft = left()
					if takeLeft {
						learn(&q.s[x], x, l, r)
					} else {
						learn(&q.s[x], x, r, l)
					}
				}
			}
			if takeLeft {
				rank[x][l] = c
				l--
			} else {
				rank[x][r] = c
				r++
			}
		}
	}
	return rank
}

func gains(rank []int, o, n [2]int) bool {
	a, b := min(rank[o[0]], rank[o[1]]), max(rank[o[0]], rank[o[1]])
	c, d := min(rank[n[0]], rank[n[1]]), max(rank[n[0]], rank[n[1]])
	return c <= a && d <= b && (c < a || d < b)
}

func blocked(rank [][]int, o []int) (int, int) {
	for i := range o {
		for j := i + 1; j < len(o); j++ {
			w := append([]int{}, o...)
			w[i], w[j] = w[j], w[i]
			n := len(o)
			nb := func(v []int, k int) [2]int { return [2]int{v[(k+n-1)%n], v[(k+1)%n]} }
			if gains(rank[o[i]], nb(o, i), nb(w, j)) && gains(rank[o[j]], nb(o, j), nb(w, i)) {
				return o[i], o[j]
			}
		}
	}
	return 0, 0
}

// ---------- the construction of Section 4 ----------

// oracle answers the comparisons; the unknown ones are decisions that are varied from run to run
type oracle struct {
	p    *partial
	dec  []bool
	at   int
	drop string
}

func (q *oracle) prefers(x, u, v int) bool {
	if r := ask(&q.p.s[x], x, u, v); r >= 0 {
		return r == 1
	}
	if q.at == len(q.dec) {
		q.dec = append(q.dec, false)
	}
	d := q.dec[q.at]
	q.at++
	if d {
		learn(&q.p.s[x], x, u, v)
	} else {
		learn(&q.p.s[x], x, v, u)
	}
	return d
}

// layer: size of the next layer and its rule; l is seated last, r = the remaining agents
func (q *oracle) layer(l int, r []int) (int, string) {
	h := len(r)
	anchored := func(j int) bool { return j == h || q.prefers(r[j-1], l, r[j]) }
	for j := 1; j <= 3 && j <= h; j++ {
		if anchored(j) {
			return j, "0"
		}
	}
	// t(j, k): t_j >= k in the notation of the paper
	t := func(j, k int) bool { return k <= h && q.prefers(r[j-1], r[k-1], l) }
	if !t(1, 4) || (!t(1, 5) && t(2, 4)) { // t_1 <= 4 and t_1 <= t_2
		return 1, "I"
	}
	if q.drop != "norule2" {
		if t(3, 6) {
			return 2, "II"
		}
		t3 := 4
		if t(3, 5) {
			t3 = 5
		}
		if !t(2, t3+1) || (t3 == 5 && anchored(4)) { // t_3 >= t_2, or t_3 = 5 and r_4 anchored
			return 2, "II"
		}
	}
	return 3, "III"
}

func from(a, n int) []int {
	r := []int{}
	for ; a <= n; a++ {
		r = append(r, a)
	}
	return r
}

func (q *oracle) order(n int) []int {
	o := []int{2, 1}
	if k, _ := q.layer(1, from(3, n)); k == 2 && q.prefers(4, n-2, 3) { // case A
		o = []int{1, 2, 3}
		if q.prefers(6, 3, 9) {
			o = []int{4, 5, 6, 3, 2, 1}
		}
	}
	type lay struct {
		at, k int // the agent seated before the layer, size
		rule  string
	}
	lays := []lay{}
	for top := max(len(o), 2); len(o) < n; {
		l := o[len(o)-1]
		k, rule := q.layer(l, from(top+1, n))
		lays = append(lays, lay{l, k, rule})
		for i := k; i >= 1; i-- {
			o = append(o, top+i)
		}
		top += k
	}
	if q.drop == "notail" {
		return o
	}
	v, L := o[0], len(lays)
	seat := func(r []int, idx ...int) { // the last agents get the order r[idx]
		for i, x := range idx {
			o[n-len(idx)+i] = r[x-1]
		}
	}
	four := func(r []int) {
		if q.prefers(r[2], r[0], r[3]) && q.prefers(r[1], r[3], r[0]) {
			seat(r, 1, 2, 4, 3)
		} else {
			seat(r, 1, 2, 3, 4)
		}
	}
	if L >= 3 && lays[L-1].k == 1 && lays[L-2].k >= 2 && lays[L-3].rule == "I" { // (*)
		R := lays[L-2].k + 2
		l, r := lays[L-3].at, from(n-R+1, n)
		if q.prefers(r[0], v, r[R-2]) {
			switch {
			case R == 4:
				four(r)
			case q.prefers(r[1], l, r[3]):
				seat(r, 2, 1, 4, 3, 5)
			case q.prefers(r[1], r[0], r[4]):
				seat(r, 1, 2, 4, 3, 5)
			case L == 3 || lays[L-4].rule != "I":
				seat(r, 3, 4, 2, 1, 5)
			default:
				seat(append([]int{l}, r...), 2, 1, 6, 3, 4, 5)
			}
		}
	} else if L >= 2 && v == 2 && lays[L-1].k == 3 && lays[L-2].rule == "I" { // (**)
		if r := from(n-3, n); q.prefers(r[0], 1, r[3]) {
			four(r)
		}
	}
	return o
}

// branches calls f for every branch of the construction, until f returns false
func branches(n int, drop string, f func(p *partial, o []int) bool) int {
	dec, count := []bool{}, 0
	for {
		q := &oracle{p: unknown(n), dec: dec, drop: drop}
		o := q.order(n)
		dec = q.dec[:q.at]
		count++
		if !f(q.p, o) {
			return count
		}
		for len(dec) > 0 && dec[len(dec)-1] {
			dec = dec[:len(dec)-1]
		}
		if len(dec) == 0 {
			return count
		}
		dec[len(dec)-1] = true
	}
}

// ---------- the tree over all layered orders ----------

type tree struct {
	orders [][]int
	nodes  int
}

func layered(n, first int) *tree {
	t := &tree{}
	var rec func(o []int, next int)
	rec = func(o []int, next int) {
		if next > n {
			t.orders = append(t.orders, append([]int{}, o...))
			return
		}
		for k := 1; k <= 3 && next+k-1 <= n; k++ {
			if next == 1 && first > 0 && k != first {
				continue
			}
			w := append([]int{}, o...)
			for i := next + k - 1; i >= next; i-- {
				w = append(w, i)
			}
			rec(w, next+k)
		}
	}
	rec(nil, 1)
	return t
}

// open: an unknown comparison between a new and an old neighbour
func (p *partial) open(x int, o, n [2]int) (int, int, bool) {
	for _, u := range n {
		for _, v := range o {
			if u != v && ask(&p.s[x], x, u, v) < 0 {
				return u, v, true
			}
		}
	}
	return 0, 0, false
}

// solve: every profile that agrees with p has a stable order in the list live. It branches
// on a comparison in the order with the fewest pairs that can still block.
func (t *tree) solve(p *partial, live []int) bool {
	t.nodes++
	next, fewest := []int{}, 1<<30
	var bx, bu, bv int
	for _, k := range live {
		o := t.orders[k]
		count, x, u, v, dead := 0, 0, 0, 0, false
		for i := 0; i < p.n && !dead; i++ {
			for j := i + 1; j < p.n && !dead; j++ {
				if !p.canBlock(o, i, j) {
					continue
				}
				a, b := around(o, i, j)
				xx := o[i]
				uu, vv, ok := p.open(xx, a, b)
				if !ok {
					a, b = around(o, j, i)
					xx = o[j]
					uu, vv, ok = p.open(xx, a, b)
				}
				if !ok { // everything about this pair is known: it blocks
					dead = true
				}
				count++
				if x == 0 {
					x, u, v = xx, uu, vv
				}
			}
		}
		if dead {
			continue
		}
		if count == 0 {
			return true
		}
		next = append(next, k)
		if count < fewest {
			fewest, bx, bu, bv = count, x, u, v
		}
	}
	if len(next) == 0 {
		rank := p.complete(func() bool { return false })
		good := 0
		for _, o := range t.orders {
			if x, _ := blocked(rank, o); x == 0 {
				good++
			}
		}
		fmt.Printf("  a profile without a stable order in the list; from its rank lists: stable %d of %d\n", good, len(t.orders))
		return false
	}
	for _, d := range [2][2]int{{bu, bv}, {bv, bu}} {
		q := *p
		learn(&q.s[bx], bx, d[0], d[1])
		if !t.solve(&q, next) {
			return false
		}
	}
	return true
}

func (t *tree) all() []int {
	r := make([]int, len(t.orders))
	for i := range r {
		r[i] = i
	}
	return r
}

func main() {
	n, _ := strconv.Atoi(os.Args[2])
	third := ""
	if len(os.Args) > 3 {
		third = os.Args[3]
	}
	last, _ := strconv.Atoi(third)
	switch os.Args[1] {
	case "tree":
		first := 0
		if len(os.Args) > 4 {
			first, _ = strconv.Atoi(os.Args[4])
		}
		for ; n <= last; n++ {
			t := layered(n, first)
			r := t.solve(unknown(n), t.all())
			fmt.Printf("n %d layered orders %d; every profile has a stable one: %v (tree nodes %d)\n", n, len(t.orders), r, t.nodes)
		}
	case "mixed":
		for ; n <= last; n++ {
			t := layered(n, 0)
			sent, bad := 0, 0
			count := branches(n, "", func(p *partial, o []int) bool {
				if p.someBlock(o) {
					sent++
					if !t.solve(p, t.all()) {
						bad++
					}
				}
				return true
			})
			fmt.Printf("n %d branches of the construction %d, sent to the tree over %d layered orders %d, without a stable order %d\n",
				n, count, len(t.orders), sent, bad)
		}
	case "construction":
		possible, found := 0, 0
		seed := uint32(1)
		coin := func() bool { seed = seed*1664525 + 1013904223; return seed>>31 == 1 }
		count := branches(n, third, func(p *partial, o []int) bool {
			if !p.someBlock(o) {
				return true
			}
			possible++
			for t := 0; t < 3000 && found < 3; t++ { // look for a profile of the branch with a block
				if x, y := blocked(p.complete(coin), o); x > 0 {
					found++
					fmt.Println("  order", o, "blocking pair in a profile of its branch", x, y)
					break
				}
			}
			return third == "" || found < 3
		})
		if third == "" {
			third = "as stated"
		}
		fmt.Printf("n %d %s: branches %d, branches in which a pair can block %d, profiles with a block %d\n", n, third, count, possible, found)
	}
}
