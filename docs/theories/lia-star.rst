Theory Reference: LIA\*
=======================

cvc5 extends linear integer arithmetic with the predicate
``int.star-contains`` of LIA\* :cite:`LevatichBPS20`.
It checks whether an integer vector is a sum of vectors from a set.
cvc5 solves these constraints using Hilbert bases, as described in
:cite:`MohamedRTB26`.

Requirements
------------

* cvc5 must be configured with Normaliz, which is licensed under the GPL:

  .. code:: bash

    ./configure.sh unrestricted --normaliz --gpl --auto-download

* The predicate takes a ``lambda``, so the logic must be higher-order:

  .. code:: smtlib

    (set-logic HO_ALL)

  Higher-order logic is disabled in ``safe`` and ``stable`` builds.

Syntax
------

.. code:: smtlib

  (int.star-contains (lambda ((x_1 Int) ... (x_n Int)) p) y_1 ... y_n)

* The lambda defines the set :math:`S = \{ (x_1, \dots, x_n) \mid p \}`.
* ``p`` is a Boolean combination of linear integer constraints over
  ``x_1``, ..., ``x_n`` only.
* ``y_1``, ..., ``y_n`` are terms of sort ``Int``.

The first argument can also be a function introduced with ``define-fun``, but
not one introduced with ``declare-fun``.

Semantics
---------

The predicate holds iff :math:`(y_1, \dots, y_n) \in S^*`, where :math:`S^*` is
the set of all finite sums of vectors of :math:`S`:

.. math::

  S^* = \{ v_1 + \dots + v_k \mid k \geq 0, \; v_1, \dots, v_k \in S \}

* A vector may be used more than once in a sum.
* The empty sum (:math:`k = 0`) is the zero vector, so the zero vector is in
  every :math:`S^*`.
* Vectors may have negative entries. Add ``(>= x_i 0)`` to ``p`` to rule them
  out.

Examples
--------

**Coins.**
A parking meter takes nickels, dimes and quarters (5, 10 and 25 cents).
Which amounts can be paid exactly?
Here :math:`S = \{5, 10, 25\}` and :math:`S^* = \{0, 5, 10, 15, 20, \dots\}`,
the multiples of 5.

.. code:: smtlib

  (set-logic HO_ALL)
  (define-fun coin ((c Int)) Bool (or (= c 5) (= c 10) (= c 25)))
  (assert (int.star-contains coin 40))
  (check-sat)
  ; sat, since 40 = 25 + 10 + 5

Replacing 40 with 42 gives ``unsat``, since 42 cents is not a sum of nickels,
dimes and quarters.

**Fewest coins.**
A second coordinate can count the coins.
Use the vector :math:`(1, c)` for a coin of value :math:`c`.
A sum of :math:`k` such vectors is :math:`(k, \mathit{total})`, so the
predicate below holds iff 40 cents can be paid with exactly ``k`` coins.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (declare-const k Int)
  (assert (int.star-contains
            (lambda ((count Int) (value Int))
              (and (= count 1) (or (= value 5) (= value 10) (= value 25))))
            k 40))
  (assert (<= k 3))
  (check-sat)
  ; sat
  (get-value (k))
  ; ((k 3)), since 40 = 25 + 10 + 5

Replacing 3 with 2 gives ``unsat``, so 3 coins are the fewest that pay 40 cents.

**Negative vectors.**
Sums of :math:`-1` reach every integer that is not positive.

.. code:: smtlib

  (set-logic HO_ALL)
  (assert (int.star-contains (lambda ((x Int)) (= x (- 1))) (- 5)))
  (check-sat)
  ; sat, since -5 = (-1) + (-1) + (-1) + (-1) + (-1)

Finite Sets Need Only LIA
-------------------------

The coin examples above do not need ``int.star-contains``, since
:math:`S = \{5, 10, 25\}` is finite.
A sum of coins is :math:`5n + 10d + 25q`, where :math:`n, d, q \geq 0` count
the nickels, dimes and quarters.
So plain linear integer arithmetic (LIA) solves the Fewest coins example:

.. code:: smtlib

  (set-logic QF_LIA)
  (set-option :produce-models true)
  (declare-const n Int) ; nickels
  (declare-const d Int) ; dimes
  (declare-const q Int) ; quarters
  (assert (and (>= n 0) (>= d 0) (>= q 0)))
  (assert (= (+ (* 5 n) (* 10 d) (* 25 q)) 40))
  (assert (<= (+ n d q) 3))
  (check-sat)
  ; sat
  (get-value (n d q))
  ; ((n 1) (d 1) (q 1))

In general, for a finite set :math:`S = \{v_1, \dots, v_m\}`, one counter per
vector suffices:

.. math::

  y \in S^* \iff y = l_1 v_1 + \dots + l_m v_m
  \text{ for some integers } l_1, \dots, l_m \geq 0

Infinite Sets Need Hilbert Bases
--------------------------------

If :math:`S` is infinite, the formula above needs a counter for each of the
infinitely many vectors of :math:`S`, and an infinite formula is not an LIA
formula.
:math:`S^*` still has a finite LIA formula :cite:`MohamedRTB26`, but finding it
takes the Hilbert basis computation below.
``int.star-contains`` lets cvc5 do this computation for you.

**Taxi rides.**
A taxi ride costs at least 2 dollars.
As in the Fewest coins example, the count comes first: use the vector
:math:`(1, c)` for a ride that costs :math:`c` dollars, where the 1 counts the
ride.
The set of rides :math:`S = \{(1, c) \mid c \geq 2\} = \{(1, 2), (1, 3),
(1, 4), \dots\}` is infinite.
Can 3 rides cost 5 dollars in total?

.. code:: smtlib

  (set-logic HO_ALL)
  (assert (int.star-contains
            (lambda ((rides Int) (cost Int)) (and (= rides 1) (>= cost 2)))
            3 5))
  (check-sat)
  ; unsat, since 3 rides cost at least 6 dollars

Replacing 3 rides with 2 gives ``sat``, since 5 = 2 + 3.

**How cvc5 solves it.**
cvc5 uses Hilbert bases :cite:`MohamedRTB26`.
By a theorem on the integer points of polyhedra, a set :math:`S` defined by a
conjunction of linear inequalities and equalities with integer coefficients
has a finite description: finitely many *module generators* :math:`G`, and a
finite *Hilbert basis* :math:`H = \{h_1, \dots, h_r\}`, such that

.. math::

  S = \{ g + l_1 h_1 + \dots + l_r h_r \mid g \in G, \;
         l_1, \dots, l_r \in \mathbb{N} \}

cvc5 computes :math:`G` and :math:`H` with the tool
`Normaliz <https://github.com/Normaliz/Normaliz>`_.
For the taxi rides, :math:`G = \{(1, 2)\}` and :math:`H = \{(0, 1)\}`: every
ride is the 2 dollar minimum :math:`(1, 2)` plus some extra dollars
:math:`(0, 1)`.

From :math:`G` and :math:`H`, cvc5 writes :math:`S^*` as a finite LIA formula.
A sum of :math:`m` rides is :math:`m` times :math:`(1, 2)` plus :math:`e`
extra dollars, and extra dollars need at least one ride:

.. code:: smtlib

  (set-logic QF_LIA)
  (declare-const m Int) ; rides
  (declare-const e Int) ; extra dollars, above 2 dollars per ride
  (assert (and (>= m 0) (>= e 0) (=> (= m 0) (= e 0))))
  (assert (= 3 m))             ; number of rides
  (assert (= 5 (+ (* 2 m) e))) ; total cost
  (check-sat)
  ; unsat

In general, a module generator :math:`g` gets a counter :math:`m \geq 0` for
the number of vectors of :math:`S` that use :math:`g`.
The vectors of :math:`H` get counters in :math:`\mathbb{N}`, which are all 0
if :math:`m = 0`.
If :math:`S` has several module generators, or :math:`p` is a disjunction,
cvc5 builds such a formula for each part of :math:`S` and adds them up, since
the star of a union is the sum of the stars.
