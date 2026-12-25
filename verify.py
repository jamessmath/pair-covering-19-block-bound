"""Run from this directory. Requires Python 3, standard library only."""
from ast import literal_eval
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_blocks():
    blocks = [[int(x) for x in line.split()] for line in Path("blocks.txt").read_text().splitlines()]
    require(len(blocks) == 19, "wrong block count")
    points = set(range(1, 72))
    pairs = set()
    for j, block in enumerate(blocks, 1):
        require(len(block) == len(set(block)) == 19 and set(block) <= points, f"bad block {j}")
        pairs.update(combinations(sorted(block), 2))
    require(pairs == set(combinations(range(1, 72), 2)), "missing pairs")
    src = Path("C71.lean").read_text().split("namespace General.C71_19\n")[1]
    rows = literal_eval(src.split("def rows : List (List Nat) := ")[1].split("\n\n")[0])
    masks = literal_eval(src.split("def masks : List Nat := ")[1].splitlines()[0])
    require(rows == [[x-1 for x in row] for row in blocks], "Lean rows differ")
    require(masks == [sum(1 << j for j, row in enumerate(blocks) if x in row)
                      for x in range(1, 72)], "Lean masks differ")
    print(f"19 blocks of size 19, {len(pairs)} pairs, Lean rows and masks agree")


def check_arithmetic():
    require(15*71 - 56*19 == 1, "ratio test")
    alpha, beta = Fraction(5, 6), Fraction(5, 42)
    cb = 71*(4*(alpha-beta)+alpha)/(1+19*(alpha-beta))
    require(17 < cb == Fraction(11005, 612) < 18, "Horsley comparison")
    # Compare the positive square roots in Hall-Horsley-Stinson by squaring.
    ratio = Fraction(19, 71)
    require(0 < 646*ratio-147 and (646*ratio-147)**2 < 937, "F(17)")
    require(0 < 684*ratio-155 and (684*ratio-155)**2 > 769, "F(18)")
    print(f"15*71 - 56*19 = 1, CB = {cb}, F(18) < 19/71 < F(17)")


def audit(log):
    expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
    seen = []
    for line in Path(log).read_text().splitlines():
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        require(match, f"unexpected audit output {line!r}")
        seen.append(match[1])
        if match[2]:
            require(set(match[2].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"extra axiom in {match[1]}")
    require(sorted(expected) == sorted(seen) and len(set(seen)) == len(seen) == 48, "audit inventory")
    require({"Review.family", "Review.finite_case", "Review.bound"} <= set(seen), "missing result")
    print(f"{len(seen)} axiom reports passed in {log}")


if __name__ == "__main__":
    check_blocks()
    check_arithmetic()
    audit(sys.argv[1] if len(sys.argv) > 1 else "axioms.txt")
