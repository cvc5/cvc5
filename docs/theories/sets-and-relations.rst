Theory Reference: Sets and Relations
====================================

Finite Sets
-----------

cvc5 supports the theory of finite sets using the following sorts, constants,
functions and predicates.  More details can be found in :cite:`BansalBRT17`.

For the C++ API examples in the table below, we assume that we have created
a :cpp:class:`TermManager <cvc5::TermManager>` object ``tm`` and a
:cpp:class:`Solver <cvc5::Solver>` object ``solver`` constructed from it.

+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
|                      | SMTLIB language                              | C++ API                                                                   |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Logic String         | append `FS` for finite sets                  | append `FS` for finite sets                                               |
|                      |                                              |                                                                           |
|                      | ``(set-logic QF_UFLIAFS)``                   | ``solver.setLogic("QF_UFLIAFS");``                                        |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Sort                 | ``(Set <Sort>)``                             | ``tm.mkSetSort(cvc5::Sort elementSort);``                                 |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Constants            | ``(declare-const X (Set Int))``              | ``Sort s = tm.mkSetSort(tm.getIntegerSort());``                           |
|                      |                                              |                                                                           |
|                      |                                              | ``Term X = tm.mkConst(s, "X");``                                          |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Union                | ``(set.union X Y)``                          | ``Term Y = tm.mkConst(s, "Y");``                                          |
|                      |                                              |                                                                           |
|                      |                                              | ``Term t = tm.mkTerm(Kind::SET_UNION, {X, Y});``                          |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Intersection         | ``(set.inter X Y)``                          | ``Term t = tm.mkTerm(Kind::SET_INTER, {X, Y});``                          |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Minus                | ``(set.minus X Y)``                          | ``Term t = tm.mkTerm(Kind::SET_MINUS, {X, Y});``                          |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Membership           | ``(set.member x X)``                         | ``Term x = tm.mkConst(tm.getIntegerSort(), "x");``                        |
|                      |                                              |                                                                           |
|                      |                                              | ``Term t = tm.mkTerm(Kind::SET_MEMBER, {x, X});``                         |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Subset               | ``(set.subset X Y)``                         | ``Term t = tm.mkTerm(Kind::SET_SUBSET, {X, Y});``                         |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Emptyset             | ``(as set.empty (Set Int))``                 | ``Term t = tm.mkEmptySet(s);``                                            |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Singleton Set        | ``(set.singleton 1)``                        | ``Term t = tm.mkTerm(Kind::SET_SINGLETON, {tm.mkInteger(1)});``           |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Emptyset tester      | ``(set.is_empty X)``                         | ``Term t = tm.mkTerm(Kind::SET_IS_EMPTY, {X});``                          |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Singleton tester     | ``(set.is_singleton X)``                     | ``Term t = tm.mkTerm(Kind::SET_IS_SINGLETON, {X});``                      |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Cardinality          | ``(set.card X)``                             | ``Term t = tm.mkTerm(Kind::SET_CARD, {X});``                              |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Insert / Finite Sets | ``(set.insert 1 2 3 (set.singleton 4))``     | ``Term one = tm.mkInteger(1);``                                           |
|                      |                                              |                                                                           |
|                      |                                              | ``Term two = tm.mkInteger(2);``                                           |
|                      |                                              |                                                                           |
|                      |                                              | ``Term three = tm.mkInteger(3);``                                         |
|                      |                                              |                                                                           |
|                      |                                              | ``Term sgl = tm.mkTerm(Kind::SET_SINGLETON, {tm.mkInteger(4)});``         |
|                      |                                              |                                                                           |
|                      |                                              | ``Term t = tm.mkTerm(Kind::SET_INSERT, {one, two, three, sgl});``         |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Complement           | ``(set.complement X)``                       | ``Term t = tm.mkTerm(Kind::SET_COMPLEMENT, {X});``                        |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Universe Set         | ``(as set.universe (Set Int))``              | ``Term t = tm.mkUniverseSet(s);``                                         |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Map                  | ``(declare-fun f (Int) Int)``                | ``Sort i = tm.getIntegerSort();``                                         |
|                      |                                              |                                                                           |
|                      | ``(set.map f X)``                            | ``Term f = tm.mkConst(tm.mkFunctionSort({i}, i), "f");``                  |
|                      |                                              |                                                                           |
|                      |                                              | ``Term t = tm.mkTerm(Kind::SET_MAP, {f, X});``                            |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+
| Filter               | ``(declare-fun p (Int) Bool)``               | ``Sort b = tm.getBooleanSort();``                                         |
|                      |                                              |                                                                           |
|                      | ``(set.filter p X)``                         | ``Term p = tm.mkConst(tm.mkFunctionSort({i}, b), "p");``                  |
|                      |                                              |                                                                           |
|                      |                                              | ``Term t = tm.mkTerm(Kind::SET_FILTER, {p, X});``                         |
+----------------------+----------------------------------------------+---------------------------------------------------------------------------+


Semantics
^^^^^^^^^

The semantics of most of the above operators (e.g., ``set.union``,
``set.inter``, difference) are straightforward.
The semantics for the universe set and complement are more subtle and explained
in the following.

The universe set ``(as set.universe (Set T))`` is *not* interpreted as the set
containing all elements of sort ``T``.
Instead it may be interpreted as any set such that all sets of sort ``(Set T)``
are interpreted as subsets of it.
In other words, it is the union of the interpretations of all (finite) sets in
our input.

For example:

.. code:: smtlib

  (declare-fun x () (Set Int))
  (declare-fun y () (Set Int))
  (declare-fun z () (Set Int))
  (assert (set.member 0 x))
  (assert (set.member 1 y))
  (assert (= z (as set.universe (Set Int))))
  (check-sat)

Here, a possible model is:

.. code:: smtlib

  (define-fun x () (set.singleton 0))
  (define-fun y () (set.singleton 1))
  (define-fun z () (set.union (set.singleton 1) (set.singleton 0)))

Notice that the universe set in this example is interpreted the same as ``z``,
and is such that all sets in this example (``x``, ``y``, and ``z``) are subsets
of it.

The set complement operator for ``(Set T)`` is interpreted relative to the
interpretation of the universe set for ``(Set T)``, and not relative to the set
of all elements of sort ``T``.
That is, for all sets ``X`` of sort ``(Set T)``, the complement operator is
such that ``(= (set.complement X) (set.minus (as set.universe (Set T)) X))``
holds in all models.

The motivation for these semantics is to ensure that the universe set for sort
``T`` and applications of set complement can always be interpreted as a finite
set in (quantifier-free) inputs, even if the cardinality of ``T`` is infinite. 
Above, notice that we were able to find a model for the universe set of sort 
``(Set Int)`` that contained two elements only.

.. note::
  In the presence of quantifiers, cvc5's implementation of the above theory
  allows infinite sets.
  In particular, the following formula is SAT (even though cvc5 is not able to
  say this):

  .. code:: smtlib

    (set-logic ALL)
    (declare-fun x () (Set Int))
    (assert (forall ((z Int)) (set.member (* 2 z) x)))
    (check-sat)

  The reason for that is that making this formula (and similar ones) `unsat` is
  counter-intuitive when quantifiers are present.


Map and Filter
^^^^^^^^^^^^^^

``set.map`` applies a function to every element of a set.
``set.filter`` keeps the elements of a set that satisfy a predicate.

.. math::

  \text{set.map}(f, A) = \{ f(x) \mid x \in A \}
  \qquad
  \text{set.filter}(p, A) = \{ x \in A \mid p(x) \}

Both operators take a function as their first argument, so they require a
higher-order logic such as ``HO_ALL``.
Higher-order logic is disabled in ``safe`` and ``stable`` builds.
The function can be a ``lambda``, or a function introduced with ``define-fun``
or ``declare-fun``.

**Map computes a set.**
Squaring the elements of :math:`\{-2, 1, 2, 3\}` gives :math:`\{1, 4, 9\}`.
The result has three elements, not four, since :math:`-2` and :math:`2` have
the same square.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (declare-const A (Set Int))
  (declare-const B (Set Int))
  (assert (= A (set.insert (- 2) 1 2 (set.singleton 3))))
  (assert (= B (set.map (lambda ((x Int)) (* x x)) A)))
  (check-sat)
  ; sat
  (get-value (B))
  ; ((B (set.union (set.singleton 9) (set.union (set.singleton 4) (set.singleton 1)))))

**Map solves for a set.**
Find two different members of ``A`` whose absolute values are both 5.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (declare-const A (Set Int))
  (declare-const x Int)
  (declare-const y Int)
  (assert (distinct x y))
  (assert (set.member x A))
  (assert (set.member y A))
  (assert (= (set.map (lambda ((z Int)) (abs z)) A) (set.singleton 5)))
  (check-sat)
  ; sat
  (get-value (x y))
  ; a possible output: ((x (- 5)) (y 5))

**Filter computes a set.**
Keeping the elements of :math:`\{-2, 1, 2, 3\}` that are greater than 1 gives
:math:`\{2, 3\}`.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (declare-const A (Set Int))
  (declare-const B (Set Int))
  (assert (= A (set.insert (- 2) 1 2 (set.singleton 3))))
  (assert (= B (set.filter (lambda ((x Int)) (> x 1)) A)))
  (check-sat)
  ; sat
  (get-value (B))
  ; ((B (set.union (set.singleton 3) (set.singleton 2))))

**Filter solves for a set.**
Find a set ``A`` that has a member greater than 10 but no even members.
Here the predicate ``even`` is introduced with ``define-fun``.

.. code:: smtlib

  (set-logic HO_ALL)
  (set-option :produce-models true)
  (define-fun even ((x Int)) Bool (= (mod x 2) 0))
  (declare-const A (Set Int))
  (declare-const x Int)
  (assert (set.member x A))
  (assert (> x 10))
  (assert (= (set.filter even A) (as set.empty (Set Int))))
  (check-sat)
  ; sat
  (get-value (x A))
  ; a possible output: ((x 11) (A (set.singleton 11)))


Below is a more extensive example on how to use finite sets:

.. api-examples::
    <examples>/api/cpp/sets.cpp
    <examples>/api/c/sets.c
    <examples>/api/java/Sets.java
    <examples>/api/python/sets.py
    <examples>/api/smtlib/sets.smt2
    :skip: py-pythonicapi


Finite Relations
----------------

cvc5 also supports the theory of finite relations, using the following sorts,
constants, functions and predicates.
More details can be found in :cite:`MengRTB17`.

+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
|                      | SMTLIB language                              | C++ API                                                                            |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Logic String         | ``(set-logic QF_ALL)``                       | ``solver.setLogic("QF_ALL");``                                                     |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Tuple Sort           | ``(Tuple <Sort_1>, ..., <Sort_n>)``          | ``std::vector<cvc5::Sort> sorts = { ... };``                                       |
|                      |                                              |                                                                                    |
|                      |                                              | ``Sort s = tm.mkTupleSort(sorts);``                                                |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
|                      | ``(declare-const t (Tuple Int Int))``        | ``Sort s_int = tm.getIntegerSort();``                                              |
|                      |                                              |                                                                                    |
|                      |                                              | ``Sort s = tm.mkTupleSort({s_int, s_int});``                                       |
|                      |                                              |                                                                                    |
|                      |                                              | ``Term t = tm.mkConst(s, "t");``                                                   |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Tuple Constructor    | ``(tuple <Term_1>, ..., <Term_n>)``          | ``Term t = tm.mkTuple({Term_1>, ..., <Term_n>});``                                 |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Unit Tuple Sort      | ``UnitTuple``                                | ``Sort s = tm.mkTupleSort({});``                                                   |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Unit Tuple           | ``tuple.unit``                               | ``Term t = tm.mkTuple({});``                                                       |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Tuple Selector       | ``((_ tuple.select i) t)``                   | ``Sort s = tm.mkTupleSort(sorts);``                                                |
|                      |                                              |                                                                                    |
|                      |                                              | ``Datatype dt = s.getDatatype();``                                                 |
|                      |                                              |                                                                                    |
|                      |                                              | ``Term c = dt[0].getSelector();``                                                  |
|                      |                                              |                                                                                    |
|                      |                                              | ``Term t = tm.mkTerm(Kind::APPLY_SELECTOR, {s, t});``                              |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Relation Sort        | ``(Relation <Sort_1>, ..., <Sort_n>)``       | ``Sort s = tm.mkSetSort(cvc5::Sort tupleSort);``                                   |
|                      |                                              |                                                                                    |
|                      | which is a syntax sugar for                  |                                                                                    |
|                      |                                              |                                                                                    |
|                      | ``(Set (Tuple <Sort_1>, ..., <Sort_n>))``    |                                                                                    |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Constants            | ``(declare-const X (Set (Tuple Int Int)``    | ``Sort s = tm.mkSetSort(tm.mkTupleSort({s_int, s_int});``                          |
|                      |                                              |                                                                                    |
|                      |                                              | ``Term X = tm.mkConst(s, "X");``                                                   |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Transpose            | ``(rel.transpose X)``                        | ``Term t = tm.mkTerm(Kind::RELATION_TRANSPOSE, X);``                               |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Transitive Closure   | ``(rel.tclosure X)``                         | ``Term t = tm.mkTerm(Kind::RELATION_TCLOSURE, X);``                                |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Join                 | ``(rel.join X Y)``                           | ``Term t = tm.mkTerm(Kind::RELATION_JOIN, X, Y);``                                 |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+
| Product              | ``(rel.product X Y)``                        | ``Term t = tm.mkTerm(Kind::RELATION_PRODUCT, X, Y);``                              |
+----------------------+----------------------------------------------+------------------------------------------------------------------------------------+

Example:

.. api-examples::
    <examples>/api/cpp/relations.cpp
    <examples>/api/c/relations.c
    <examples>/api/java/Relations.java
    <examples>/api/python/relations.py
    <examples>/api/smtlib/relations.smt2
    :skip: py-pythonicapi
