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
Which amounts can coins of 3 and 5 pay exactly?
Here :math:`S = \{3, 5\}` and :math:`S^* = \{0, 3, 5, 6, 8, 9, 10, \dots\}`.

.. code:: smtlib

  (set-logic HO_ALL)
  (define-fun coin ((c Int)) Bool (or (= c 3) (= c 5)))
  (assert (int.star-contains coin 8))
  (check-sat)
  ; sat, since 8 = 3 + 5

Replacing 8 with 7 gives ``unsat``, since no sum of 3s and 5s is 7.

**Counting coins.**
A second coordinate can count the coins.
Use the vector :math:`(1, c)` for a coin of value :math:`c`.
A sum of :math:`k` such vectors is :math:`(k, \mathit{total})`, so the
predicate below holds iff 19 can be paid with exactly ``k`` coins.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (declare-const k Int)
  (assert (int.star-contains
            (lambda ((count Int) (value Int))
              (and (= count 1) (or (= value 3) (= value 5))))
            k 19))
  (check-sat)
  ; sat
  (get-value (k))
  ; ((k 5)), since 19 = 3 + 3 + 3 + 5 + 5

Adding ``(assert (< k 5))`` gives ``unsat``, since 19 cannot be paid with fewer
than 5 coins.

**Negative vectors.**
Sums of :math:`-1` reach every integer that is not positive.

.. code:: smtlib

  (set-logic HO_ALL)
  (assert (int.star-contains (lambda ((x Int)) (= x (- 1))) (- 5)))
  (check-sat)
  ; sat, since -5 = (-1) + (-1) + (-1) + (-1) + (-1)
