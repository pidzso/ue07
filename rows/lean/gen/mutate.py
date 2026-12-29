# Mutation tests: python gen/mutate.py <outdir> [prefix]
# writes changed copies of the Lean files into <outdir>; no copy may compile.
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.dirname(here)
out = sys.argv[1]
prefix = sys.argv[2] if len(sys.argv) > 2 else "mut-"
le = "\u2264"
MP_OLD = "Prefers P x p r \u2192 Prefers P y p r"
MP_NEW = "Prefers P y p r \u2192 Prefers P x p r"
# (name of the copy, file, what is changed, [(old text, new text, number of occurrences)])
MUT = [
    ("path-mplus", "Path.lean", "the crossing condition reversed", [(MP_OLD, MP_NEW, 1)]),
    ("potential-mplus", "Potential.lean", "the crossing condition reversed", [(MP_OLD, MP_NEW, 1)]),
    ("potential-mminus", "Potential.lean", "the condition (M-) replaced by (M+)", [(MP_NEW, MP_OLD, 1)]),
    ("potential-six", "Potential.lean", "six agents in place of five",
     [("(hn : n " + le + " 5)", "(hn : n " + le + " 6)", 5)]),
    ("fixed-mplus", "Fixed.lean", "the crossing condition reversed", [(MP_OLD, MP_NEW, 1)]),
    ("fixed-mminus", "Fixed.lean", "the condition (M-) replaced by (M+)", [(MP_NEW, MP_OLD, 1)]),
    ("swaps-ranking", "Swaps.lean", "agent 1 prefers 3 to 2, in both forms of the list",
     [("![[1, 2, 3, 5, 4],", "![[2, 1, 3, 5, 4],", 1), ("![![0, 1, 2, 3, 5, 4],", "![![0, 2, 1, 3, 5, 4],", 1)]),
    ("swaps-start", "Swaps.lean", "the triangles start with 1 2 5 and 3 4 6",
     [("![0, 1, 5, 2, 3, 4]", "![0, 1, 4, 2, 3, 5]", 1), ("![0, 1, 3, 4, 5, 2]", "![0, 1, 3, 4, 2, 5]", 1)]),
    ("universal-three", "Universal.lean", "three agents instead of four",
     [("(hn : 4 " + le + " n)", "(hn : 3 " + le + " n)", 2)]),
    ("threeclass-w5", "ThreeClass.lean", "|W| at least 5",
     [("min 6 ", "min 5 ", 2), ("s.w = 6", "s.w = 5", 1), ("s'.w = 6", "s'.w = 5", 1),
      ("(hW : 6 " + le, "(hW : 5 " + le, 2), ("(h2 : 6 " + le, "(h2 : 5 " + le, 1)]),
    ("threeclass-u2", "ThreeClass.lean", "two agents in U",
     [("s.u + 1 else s.u) " + le + " 3", "s.u + 1 else s.u) " + le + " 2", 4), ("s.u = 3", "s.u = 2", 1),
      ("s'.u = 3", "s'.u = 2", 1), ("3 < cnt g 0", "2 < cnt g 0", 2), ("cnt g 0 n = 3", "cnt g 0 n = 2", 1),
      ("cl x = 0).card = 3", "cl x = 0).card = 2", 3)]),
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
