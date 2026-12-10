###############################################################################
#
#  Unary Operators
#
###############################################################################

Base.:-(apre::ActionPolyRingElem) = parent(apre)(-data(apre))

###############################################################################
#
#  Binary Operators
#
###############################################################################

function Base.:+(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(data(p) + data(q))
end

function Base.:-(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(data(p) - data(q))
end

function Base.:*(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(data(p) * data(q))
end

function Base.:/(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(data(p) / data(q))
end

function divexact(p::PolyT, q::PolyT; check::Bool = true) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  is_zero(q) && !is_trivial(parent(q)) && throw(DivideError())
  return parent(p)(divexact(data(p), data(q); check))
end

function divides(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  flag, res = divides(data(p), data(q))
  return flag, parent(p)(res)
end

function Base.div(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(div(data(p), data(q)))
end

function Base.divrem(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p).(divrem(data(p), data(q)))
end

function mod(p::PolyT, q::PolyT) where {PolyT<:ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(mod(data(p), data(q)))
end

###############################################################################
#
#  gcd and lcm
#
###############################################################################

function gcd(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(gcd(data(p), data(q)))
end

function lcm(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  return parent(p)(lcm(data(p), data(q)))
end

###############################################################################
#
#  Remove and valuation
#
###############################################################################

function remove(z::PolyT, p::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(z, p)
  val, q = remove(data(z), data(p))
  return val, parent(z)(q)
end

valuation(z::PolyT, p::PolyT) where {PolyT <: ActionPolyRingElem} = remove(z, p)[1]

###############################################################################
#
#  Comparison
#
###############################################################################

Base.:(==)(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem} = parent(p) === parent(q) && data(p) == data(q)

@doc raw"""
    isless(var1::ActionPolyRingElem, var2::ActionPolyRingElem) -> Bool

Return `true` if `var1` is less than `var2` with respect to the Riquier ranking on
the action polynomial ring that contains the jet variables `var1` and `var2`. For comparing
action polynomials with respect to Ritt ordering, use [`is_ritt_less`](@ref is_ritt_less).
"""
function Base.isless(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  apr = parent(p)
  @req is_gen(p) && is_gen(q) "Not jet variables in comparison"

  return __is_less_jet(riquier_matrix(ranking(apr)), n_action_indeterminates(apr), __vtj(p), __vtj(q))
end

@doc raw"""
    is_ritt_less(p::ActionPolyRingElem, q::ActionPolyRingElem) -> Bool

Return `true` if `p` is smaller than `q` with respect to the Ritt ordering (associated to the
ranking) on the action polynomial ring containing `p` and `q`, otherwise return `false`.
"""
function is_ritt_less(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  if is_constant(p)
    if is_zero(p)
      is_zero(q) && return false
      return true
    end
    is_constant(q) && return false
    return true
  end

  is_constant(q) && return false

  ld_p = leader(p)
  ld_q = leader(q)

  ld_p < ld_q && return true
  ld_q < ld_p && return false

  return degree(p, ld_p) < degree(q, ld_p)
end

### Hashes ###
function Base.hash(p::DifferencePolyRingElem, h::UInt)
  b = 0x475b3fa701aa3148 % UInt
  h = hash(parent(p), h)
  h = hash(data(p), h)
  return xor(h, b)
end

function Base.hash(p::DifferentialPolyRingElem, h::UInt)
  b = 0x5c93cee72de560dd % UInt
  h = hash(parent(p), h)
  h = hash(data(p), h)
  return xor(h, b)
end

###############################################################################
#
#  Unsafe functions
#
###############################################################################

zero!(a::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, zero!(data(a)))

one!(a::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, one!(data(a)))

neg!(z::PolyT, a::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(z, neg!(data(z), data(a)))

function fit!(a::PolyT, n::Int) where {PolyT <: ActionPolyRingElem}
  fit!(data(a), n)
  __set_is_perm_up_to_date!(a, false)
  return a
end

add!(a::PolyT, b::PolyT, c::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, add!(data(a), data(b), data(c)))

add!(a::PolyT, b::PolyT, c::RingElement) where {PolyT <: ActionPolyRingElem} = __set_data!(a, add!(data(a), data(b), c))

add!(a::PolyT, b::RingElement, c::PolyT) where {PolyT <: ActionPolyRingElem} = add!(a, c, b)

sub!(a::PolyT, b::PolyT, c::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, sub!(data(a), data(b), data(c)))

sub!(a::PolyT, b::PolyT, c::RingElement) where {PolyT <: ActionPolyRingElem} = __set_data!(a, sub!(data(a), data(b), c))

sub!(a::PolyT, b::RingElement, c::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, sub!(data(a), b, data(c)))

mul!(a::PolyT, b::PolyT, c::PolyT) where {PolyT <: ActionPolyRingElem} = __set_data!(a, mul!(data(a), data(b), data(c)))

mul!(a::PolyT, b::PolyT, c::RingElement) where {PolyT <: ActionPolyRingElem} = __set_data!(a, mul!(data(a), data(b), c))

mul!(a::PolyT, b::RingElement, c::PolyT) where {PolyT <: ActionPolyRingElem} = mul!(a, c, b)

