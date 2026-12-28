# Swap-stable seatings under ranked preferences

This repository holds two papers by Balazs Pejo with their programs and Lean files. In both, agents rank each other and are seated, and a seating is stable if no two agents both gain by trading places. The papers cite each other, and each one can be read on its own.

| Folder | Paper | Subject |
|---|---|---|
| `rows` | `rows/ue07-rows.pdf`, "Swap-stable seatings in rows and at round tables under ranked preferences" | the seats form a path or a cycle; an agent compares the neighbours it has before and after a trade |
| `tables` | `tables/ue07-tables.pdf`, "Swap-stable seatings at separate tables under iteratively mutually best preferences" | the seats form separate tables of given sizes; an agent compares the companions at its table before and after a trade |

Each folder has its own `README.md`, which lists the command, the expected output and the run time for every computed statement of its paper, and a folder `lean` with the Lean 4 formalization of part of the results. Run the commands of a paper from its folder. No program of one folder uses a file of the other.

## License

The programs and the Lean files are under the MIT license (`LICENSE`). The papers are not covered by it.
