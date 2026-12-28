// Three classes of agents on the path, every agent indifferent inside each class.
// Whether an order is stable depends only on the word of the classes along the path.
// The search builds words letter by letter and leaves a partial word as soon as two
// of its agents with known neighbours block.
//
// usage: go run . theorem LO HI
// the class preferences of Theorem F with |U| = |V| = 3 and |W| = LO, ..., HI
//
// usage: go run . all LO HI
// for n = LO, ..., HI all sizes of three non-empty classes and all 216 choices of
// one strict ranking of the classes for each class
package main

import (
	"fmt"
	"os"
	"strconv"
)

type ranks [3][3]int // rank[c][d]: place of the class d for an agent of the class c, 0 is best

// gain: the neighbours n1, n2 beat o1, o2: at least as good place by place, and once better
func gain(rk *[3]int, n1, n2, o1, o2 int) bool {
	a, b, c, d := rk[n1], rk[n2], rk[o1], rk[o2]
	if a > b {
		a, b = b, a
	}
	if c > d {
		c, d = d, c
	}
	return a <= c && b <= d && (a < c || b < d)
}

// inner: the inner agents at the places i < j block
func inner(w []int, rk *ranks, i, j int) bool {
	x, y := w[i], w[j]
	if j == i+1 { // they keep each other
		return rk[x][w[j+1]] < rk[x][w[i-1]] && rk[y][w[i-1]] < rk[y][w[j+1]]
	}
	return gain(&rk[x], w[j-1], w[j+1], w[i-1], w[i+1]) && gain(&rk[y], w[i-1], w[i+1], w[j-1], w[j+1])
}

// ends: the two end agents block
func ends(w []int, rk *ranks) bool {
	n := len(w)
	x, y := w[0], w[n-1]
	return n > 2 && rk[x][w[n-2]] < rk[x][w[1]] && rk[y][w[1]] < rk[y][w[n-2]]
}

// find: a stable word with cnt[c] letters c, or nil
func find(cnt [3]int, rk *ranks) []int {
	n := cnt[0] + cnt[1] + cnt[2]
	w := make([]int, 0, n)
	var rec func() bool
	rec = func() bool {
		if j := len(w) - 2; j >= 2 { // the neighbours of the agent at j are known now
			for i := 1; i < j; i++ {
				if inner(w, rk, i, j) {
					return false
				}
			}
		}
		if len(w) == n {
			return !ends(w, rk)
		}
		for c := 0; c < 3; c++ {
			if cnt[c] > 0 {
				cnt[c]--
				w = append(w, c)
				if rec() {
					return true
				}
				w = w[:len(w)-1]
				cnt[c]++
			}
		}
		return false
	}
	if rec() {
		return w
	}
	return nil
}

func letters(w []int) string {
	s := ""
	for _, c := range w {
		s += string("UVW"[c])
	}
	return s
}

func main() {
	lo, _ := strconv.Atoi(os.Args[2])
	hi, _ := strconv.Atoi(os.Args[3])
	if os.Args[1] == "theorem" {
		rk := ranks{{1, 0, 2}, {2, 1, 0}, {0, 2, 1}} // U: V>U>W, V: W>V>U, W: U>W>V
		for k := lo; k <= hi; k++ {
			if w := find([3]int{3, 3, k}, &rk); w != nil {
				fmt.Printf("n=%d |W|=%d stable order %s\n", k+6, k, letters(w))
			} else {
				fmt.Printf("n=%d |W|=%d no stable order\n", k+6, k)
			}
		}
		return
	}
	perms := [6][3]int{{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}}
	for n := lo; n <= hi; n++ {
		cases, fails := 0, 0
		for p := 0; p < 216; p++ {
			rk := ranks{perms[p%6], perms[p/6%6], perms[p/36]}
			for a := 1; a <= n-2; a++ {
				for b := 1; a+b <= n-1; b++ {
					cases++
					if find([3]int{a, b, n - a - b}, &rk) == nil {
						fails++
						fmt.Println("  no stable order: ranks of the classes", rk, "sizes", a, b, n-a-b)
					}
				}
			}
		}
		fmt.Printf("n=%d cases %d without a stable order %d\n", n, cases, fails)
	}
}
