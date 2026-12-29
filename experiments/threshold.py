"""Compare rank counts with direct enumeration of all possible labels."""

import csv
import sys

from src.rank import optimal_success
from tests.blocks import best_success


def main():
    output = csv.writer(sys.stdout, lineterminator="\n")
    output.writerow(["n", "m", "row_lists", "success"])
    with open("data/cases.csv", newline="", encoding="utf-8") as cases:
        for case in csv.DictReader(cases):
            n, m = int(case["n"]), int(case["m"])
            success = optimal_success(n, m)
            if success != best_success(n, m):
                raise ValueError(f"Rank and label counts disagree at n={n}, m={m}")
            output.writerow([n, m, 1 << (n * m), success])


if __name__ == "__main__":
    main()
