# Notes on the check

The proof needs no computation outside Lean. One example in the paper, a group of Fitting height four whose graph has exactly one universal vertex (Appendix C), is not in Lean. Run `python3 height_four.py` in this folder to check it. It needs only Python and takes a few seconds. The commands are in the [result README](../README.md), and the statements, assumptions and file guide are in the [Lean README](../lean/README.md).

The paper quotes a published result of Lewis on groups of Fitting height four whose graph is disconnected. That result is not formalized, and the theorem and the conjecture do not depend on it.

## Further credits

- Mark L. Lewis, [Bounding Fitting heights of character degree graphs](https://doi.org/10.1006/jabr.2001.8831) (2001), proved the bound four for some classes of graphs.
- Xianxiu Zhang, [master’s thesis on several classes of character degree graphs](https://www.xueweilunwen.com/doc/513419) (Southwest University, 2009, in Chinese). Its abstract reports the bound four for three special cases.
- Xianxiu Zhang and Guangxiang Zhang, [Bounding Fitting heights of two classes of character degree graphs](https://doi.org/10.1142/S1005386714000315) (2014), proved the bound four for two further classes.
- Carlo Casolo, Silvio Dolfi, Emanuele Pacifici and Lucia Sanus, [Groups whose prime graph on conjugacy class sizes has few complete vertices](https://doi.org/10.1016/j.jalgebra.2012.04.013) (2012), proved the corresponding result for conjugacy class sizes, with the bound three.
- I. Martin Isaacs's book *Character Theory of Finite Groups* is the reference for Itô's theorem, Clifford theory and the Glauberman correspondence.
- Karl Zsigmondy, [Zur Theorie der Potenzreste](https://doi.org/10.1007/BF01692444) (1892), is the reference for primitive prime divisors.
