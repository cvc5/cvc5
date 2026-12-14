/******************************************************************************
 * This file is part of the cvc5 project.
 *
 * Copyright (c) 2009-2026 by the authors listed in the file AUTHORS
 * in the top-level source directory and their institutional affiliations.
 * All rights reserved.  See the file COPYING in the top-level source
 * directory for licensing information.
 * ****************************************************************************
 *
 * The cvc5 java API.
 */

package io.github.cvc5;

import java.util.Iterator;
import java.util.NoSuchElementException;

/**
 * A cvc5 datatype.
 */
public class Datatype extends AbstractPointer implements Iterable<DatatypeConstructor>
{
  // region construction and destruction
  Datatype(NativeContext ctx, long pointer)
  {
    super(ctx, pointer, Datatype::deletePointer);
  }

  private static native void deletePointer(long pointer);

  // endregion

  /**
   * Syntactic equality operator.
   *
   * @param dt The datatype to compare to for equality.
   * @return True if the datatypes are equal.
   */
  @Override
  public boolean equals(Object dt)
  {
    if (this == dt)
    {
      return true;
    }
    if (dt == null || getClass() != dt.getClass())
    {
      return false;
    }
    Datatype datatype = (Datatype) dt;
    if (this.pointer == datatype.pointer)
    {
      return true;
    }
    return equals(getPointer(), datatype.getPointer());
  }

  private native boolean equals(long pointer1, long pointer2);

  /**
   * Get the datatype constructor at a given index.
   * @param idx The index of the datatype constructor to return.
   * @return The datatype constructor with the given index.
   */
  public DatatypeConstructor getConstructor(int idx)
  {
    long constructorPointer = getConstructor(getPointer(), idx);
    return new DatatypeConstructor(ctx, constructorPointer);
  }

  private native long getConstructor(long pointer, int index);

  /**
   * Get the datatype constructor with the given name.
   * This is a linear search through the constructors, so in case of multiple,
   * similarly-named constructors, the first is returned.
   * @param name The name of the datatype constructor.
   * @return The datatype constructor with the given name.
   */
  public DatatypeConstructor getConstructor(String name)
  {
    long constructorPointer = getConstructor(getPointer(), name);
    return new DatatypeConstructor(ctx, constructorPointer);
  }

  private native long getConstructor(long pointer, String name);

  /**
   * Get the datatype constructor with the given name.
   * This is a linear search through the constructors and their selectors, so
   * in case of multiple, similarly-named selectors, the first is returned.
   * @param name The name of the datatype selector.
   * @return The datatype selector with the given name.
   */
  public DatatypeSelector getSelector(String name)
  {
    long selectorPointer = getSelector(getPointer(), name);
    return new DatatypeSelector(ctx, selectorPointer);
  }

  private native long getSelector(long pointer, String name);

  /**
   * Get the name of this Datatype.
   *
   * @return The name of this Datatype.
   */
  public String getName()
  {
    return getName(getPointer());
  }

  private native String getName(long pointer);

  /**
   * Get the number of constructors for this Datatype.
   *
   * @return The number of constructors for this Datatype.
   */
  public int getNumConstructors()
  {
    return getNumConstructors(getPointer());
  }

  private native int getNumConstructors(long pointer);

  /**
   * Get the parameters of this datatype.
   *
   * @api.note This method is experimental and may change in future versions.
   *
   * @return The parameters of this datatype, if it is parametric. An exception.
   * is thrown if this datatype is not parametric.
   */
  public Sort[] getParameters()
  {
    long[] sortPointers = getParameters(getPointer());
    Sort[] sorts = Utils.getSorts(ctx, sortPointers);
    return sorts;
  }

  private native long[] getParameters(long pointer);

  /**
   * Determine if this datatype is parametric.
   *
   * @api.note This method is experimental and may change in future versions.
   *
   * @return True if this datatype is parametric.
   */
  public boolean isParametric()
  {
    return isParametric(getPointer());
  }

  private native boolean isParametric(long pointer);

  /**
   * Determine if this datatype corresponds to a co-datatype.
   *
   * @return True if this datatype corresponds to a co-datatype.
   */
  public boolean isCodatatype()
  {
    return isCodatatype(getPointer());
  }

  private native boolean isCodatatype(long pointer);

  /**
   * Determine if this datatype corresponds to a tuple.
   *
   * @return True if this datatype corresponds to a tuple.
   */
  public boolean isTuple()
  {
    return isTuple(getPointer());
  }

  private native boolean isTuple(long pointer);

  /**
   * Determine if this datatype corresponds to a record.
   *
   * @api.note This method is experimental and may change in future versions.
   *
   * @return True if this datatype corresponds to a record.
   */
  public boolean isRecord()
  {
    return isRecord(getPointer());
  }

  private native boolean isRecord(long pointer);

  /**
   * Determine if this datatype is finite.
   *
   * @return True if this datatype is finite
   */
  public boolean isFinite()
  {
    return isFinite(getPointer());
  }

  private native boolean isFinite(long pointer);

  /**
   * Is this datatype well-founded? If this datatype is not a codatatype,
   * this returns false if there are no values of this datatype that are of
   * finite size.
   *
   * @return True if this datatype is well-founded.
   */
  public boolean isWellFounded()
  {
    return isWellFounded(getPointer());
  }

  private native boolean isWellFounded(long pointer);

  /**
   * Determine if this datatype has nested recursion.
   *
   * A datatype has nested recursion if, in the sorts of its selectors, it
   * occurs beneath a sort constructor that is not a datatype, either directly
   * or through other datatypes. For example, a datatype {@code D} with a
   * selector of sort {@code (Array Int D)} has nested recursion. If this
   * datatype is parametric, occurrences of its instances are also considered.
   *
   * Datatypes with nested recursion are only supported with the expert option
   * {@code dt-nested-rec}.
   *
   * @return True if this datatype has nested recursion.
   */
  public boolean hasNestedRecursion()
  {
    return hasNestedRecursion(getPointer());
  }

  private native boolean hasNestedRecursion(long pointer);

  /**
   * Determine if this Datatype is a null object.
   *
   * @return True if this Datatype is a null object.
   */
  public boolean isNull()
  {
    return isNull(getPointer());
  }

  private native boolean isNull(long pointer);

  /**
   * Provide a string representation of the native datatype.
   *
   * @param pointer The native memory address pointing to the datatype.
   * @return A string representation of this datatype.
   */
  protected native String toString(long pointer);

  /**
   * ConstIterator is an implementation of the {@link Iterator} interface for iterating over
   * a collection of {@code DatatypeConstructor} objects.
   * It provides read-only access to the elements.
   */
  public class ConstIterator implements Iterator<DatatypeConstructor>
  {
    private int currentIndex;
    private int size;

    /**
     * Constructs a new ConstIterator.
     */
    public ConstIterator()
    {
      currentIndex = -1;
      size = getNumConstructors();
    }

    @Override
    public boolean hasNext()
    {
      return currentIndex < size - 1;
    }

    @Override
    public DatatypeConstructor next()
    {
      if (currentIndex >= size - 1)
      {
        throw new NoSuchElementException();
      }
      currentIndex++;

      return getConstructor(currentIndex);
    }
  }

  @Override
  public Iterator<DatatypeConstructor> iterator()
  {
    return new ConstIterator();
  }

  /**
   * Get the hash value of a datatype.
   * @return The hash value.
   */
  @Override
  public int hashCode()
  {
    return Long.hashCode(hashCode(getPointer()));
  }

  private native long hashCode(long pointer);
}
