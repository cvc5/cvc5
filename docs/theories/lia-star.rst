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
