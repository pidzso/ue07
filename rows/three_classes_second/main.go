// Three classes of agents on the path, second program: every complete word of the
// classes is listed and tested from the definition. Two agents trade places, the new
// neighbours of each are read off, and compared with the old ones.
//
// usage: go run . theorem LO HI
// the class preferences of Theorem F with |U| = |V| = 3 and |W| = LO, ..., HI:
// number of words and of stable words
//
// usage: go run . all LO HI
// for n = LO, ..., HI all sizes of three classes (a class may be empty) and all 216
// choices of one strict ranking of the classes for each class
package main

import (
	"fmt"
	"os"
	"strconv"
)

type profile [3][3]int // place of the class d for an agent of the class c, 0 is best

// beats: ranks of new and old neighbours, one or two each; the new set is at least as
// good, and strictly better somewhere or larger
func beats(nw, od []int) bool {
	if len(nw) < len(od) {
		return false
	}
	if len(od) == 1 {
		if len(nw) == 2 {
			return min(nw[0], nw[1]) <= od[0]
		}
		return nw[0] < od[0]
	}
	a, b := min(nw[0], nw[1]), max(nw[0], nw[1])
	c, d := min(od[0], od[1]), max(od[0], od[1])
	return a <= c && b <= d && (a < c || b < d)
}

// gains: the agent at x gains when it trades places with the agent at y
func gains(w []int, p *profile, x, y int) bool {
	var od, nw [2]int
	i, j := 0, 0
	for _, q := range [2]int{x - 1, x + 1} {
		if q >= 0 && q < len(w) {
			od[i] = p[w[x]][w[q]]
			i++
		}
	}
	for _, q := range [2]int{y - 1, y + 1} {
		if q >= 0 && q < len(w) {
			if q == x { // the agent of y sits there after the trade
				q = y
			}
			nw[j] = p[w[x]][w[q]]
			j++
		}
	}
	return beats(nw[:j], od[:i])
}

func stable(w []int, p *profile) bool {
	for d := 1; d < len(w); d++ {
		for i := 0; i+d < len(w); i++ {
			if gains(w, p, i, i+d) && gains(w, p, i+d, i) {
				return false
			}
		}
	}
	return true
}

// words calls f for every word with c[k] letters k, until f returns false
func words(c [3]int, f func([]int) bool) {
	w := make([]int, c[0]+c[1]+c[2])
	var rec func(k int) bool
	rec = func(k int) bool {
		if k == len(w) {
			return f(w)
		}
		for x := 0; x < 3; x++ {
			if c[x] > 0 {
				c[x]--
				w[k] = x
				r := rec(k + 1)
				c[x]++
				if !r {
					return false
				}
			}
		}
		return true
	}
	rec(0)
}

func main() {
	lo, _ := strconv.Atoi(os.Args[2])
	hi, _ := strconv.Atoi(os.Args[3])
	if os.Args[1] == "theorem" {
		p := profile{{1, 0, 2}, {2, 1, 0}, {0, 2, 1}} // U: V>U>W, V: W>V>U, W: U>W>V
		for k := lo; k <= hi; k++ {
			all, good := 0, 0
			words([3]int{3, 3, k}, func(w []int) bool {
				all++
				if stable(w, &p) {
					good++
				}
				return true
			})
			fmt.Printf("n=%d |W|=%d words %d stable %d\n", k+6, k, all, good)
		}
		return
	}
	perms := [][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}
	for n := lo; n <= hi; n++ {
		cases, fails := 0, 0
		for x := 0; x < 216; x++ {
			p := profile{perms[x%6], perms[x/6%6], perms[x/36]}
			for u := 0; u <= n; u++ {
				for v := 0; u+v <= n; v++ {
					cases++
					found := false
					words([3]int{u, v, n - u - v}, func(w []int) bool {
						found = stable(w, &p)
						return !found
					})
					if !found {
						fails++
						fmt.Println("  no stable order: ranks of the classes", p, "sizes", u, v, n-u-v)
					}
				}
			}
		}
		fmt.Printf("n=%d cases %d without a stable order %d\n", n, cases, fails)
	}
}
