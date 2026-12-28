# Mutation tests: python gen/mutate.py <outdir> [prefix]
# writes changed copies of the Lean files into <outdir>; no copy may compile.
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.dirname(here)
out = sys.argv[1]
prefix = sys.argv[2] if len(sys.argv) > 2 else "mut-"
le = "\u2264"
neg = "\u00ac"
AND = "\u2227"
# (name of the copy, file, what is changed, [(old text, new text, number of occurrences)])
MUT = [
    ("threshold-two", "Threshold.lean", "odd cliques exceed the singletons by two only",
     [("+ 3 " + le + " #{l | Odd (size l)", "+ 2 " + le + " #{l | Odd (size l)", 2)]),
    ("existence-three", "Existence.lean", "odd cliques may exceed the singletons by three",
     [(le + " #{l | size l = 1} + 2) :", le + " #{l | size l = 1} + 3) :", 1)]),
    ("existence-nine", "Existence.lean", "RS-stable partitions for nine agents",
     [("Fintype.card A " + le + " 8", "Fintype.card A " + le + " 9", 1)]),
    ("triangles-row", "Triangles.lean", "A and A' rank C before x, in the table, its code and the lists",
     [("![0, 0, 5, 5, 4, 4, 3, 1, 2]", "![0, 0, 5, 5, 3, 3, 4, 1, 2]", 2), ("213445500", "214335500", 2),
      ("[1, 7, 8, 6, 4, 5, 2, 3]", "[1, 7, 8, 4, 5, 6, 2, 3]", 1),
      ("[0, 7, 8, 6, 4, 5, 2, 3]", "[0, 7, 8, 4, 5, 6, 2, 3]", 1)]),
    ("triangles-order", "Triangles.lean", "the further agents rank the nine in the order A, A', B, ..., z",
     [("![6, 7, 2, 3, 4, 5, 1, 8, 0]", "![0, 1, 2, 3, 4, 5, 6, 7, 8]", 1), ("0x081543276", "0x876543210", 1)]),
    ("twocliques-four", "TwoCliques.lean", "cycles of length at least four",
     [("3 " + le + " Function.minimalPeriod f x", "4 " + le + " Function.minimalPeriod f x", 1)]),
    ("strong-none", "StrongArrows.lean", "strong arrows allowed",
     [(neg + " (Prefers P x y x' " + AND + " Prefers P x z x'))", "True)", 2)]),
    ("small-five", "Small.lean", "agent 0 prefers 1 to 2, in the list and in the table",
     [("![[2, 1, 3, 4],", "![[1, 2, 3, 4],", 1), ("![![0, 2, 1, 3, 4],", "![![0, 1, 2, 3, 4],", 1)]),
    ("small-six", "Small.lean", "034 | 125 in place of 035 | 124",
     [("![0, 1, 1, 0, 1, 0]", "![0, 1, 1, 0, 0, 1]", 1)]),
]
for name, f, what, reps in MUT:
    s = open(os.path.join(src, f), encoding="utf-8").read()
    for a, b, k in reps:
        assert s.count(a) == k, (name, a.encode("ascii", "backslashreplace"), s.count(a))
        s = s.replace(a, b)
    p = os.path.join(out, prefix + name + ".lean")
    with open(p, "w", encoding="utf-8", newline="\n") as h:
        h.write(s)
    print(prefix + name + ".lean:", f, "-", what)
