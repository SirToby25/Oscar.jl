# The content of this file is intended for subroutines of future algorithms

###############################################################################
#
#  Conversion type
#
###############################################################################

# Jet variables are only ever appended to the inner polynomial ring, so the stored inner indices stay valid when new jet
# variables are added after the construction of the conversion data.
struct __AlgebraicConversionData{
    T <: RingElement,
    A <: ActionPolyRing{T},
    M <: MPolyRing{T},
    S  # Supported vars type
}
  apr::A
  mpr::M
  var_idxs::Vector{Int} # inner index of the k-th variable of mpr
  supported_vars::S
end

###############################################################################
#
#  Variable extraction
#
###############################################################################

function __extract_occ_vars(R::ActionPolyRing{T}, F::AbstractVector{<:ActionPolyRingElem{T}}) where {T <: RingElement}
  @req all(p -> parent(p) === R, F) "All polynomials must belong to the same ring"

  var_set = Set{elem_type(R)}()
  for p in F
    union!(var_set, vars(p; sorted = false))
  end

  return collect(var_set)
end

###############################################################################
#
#  Construction
#
###############################################################################

function __algebraic_conversion_data(apr::ActionPolyRing{T}, jet_vars::AbstractVector{<:ActionPolyRingElem{T}}; revsort::Bool = true) where {T <: RingElement}
  @req all(is_gen(v) && parent(v) === apr for v in jet_vars) "Invalid jet variables or parent mismatch"
  @req allunique(jet_vars) "The provided vector of jet variables contains duplicates"

  if revsort
    jet_vars = sort(jet_vars; rev = true)
  end

  var_idxs = Int[__upoly_idx(v) for v in jet_vars]
  S, _ = polynomial_ring(coefficient_ring(apr), length(jet_vars); cached = false)
  return __AlgebraicConversionData(apr, S, var_idxs, Set(jet_vars))
end

# A helper for constructing conversion data from a list of polynomials that need not be jet variables. The occurring jet variables
# are sorted automatically, starting with the largest. It is intended to be used for vectors of equations and inequations in algebraic
# systems.
__algebraic_conversion_data_from_polys(apr::ActionPolyRing{T}, F::AbstractVector{<:ActionPolyRingElem{T}}) where {T <: RingElement} =
  __algebraic_conversion_data(apr, __extract_occ_vars(apr, F))

###############################################################################
#
#  Applying conversions
#
###############################################################################

# FLINT computes `degrees` natively and unpacks a whole exponent vector in a single call, while for `Generic.MPoly` the
# exponents are stored in a matrix, so `var_indices` and `exponent` are cheap lookups there.
__occurring_var_idxs(p::MPolyRingElem) = findall(>(0), degrees(p))
__occurring_var_idxs(p::AbstractAlgebra.Generic.MPoly) = var_indices(p)

# Return the matrix whose `t`-th column contains the exponents of the variables with the indices `idxs` in the `t`-th term of `p`
function __exponent_matrix(p::MPolyRingElem, idxs::AbstractVector{Int})
  K = Matrix{Int}(undef, length(idxs), length(p))
  v = Vector{Int}(undef, nvars(parent(p)))
  for t in 1:length(p)
    K[:, t] = view(exponent_vector!(v, p, t), idxs)
  end
  return K
end

__exponent_matrix(p::AbstractAlgebra.Generic.MPoly, idxs::AbstractVector{Int}) = [exponent(p, t, j) for j in idxs, t in 1:length(p)]

# Return the polynomial in `R` obtained from `p` by replacing the `k`-th variable in `src` by the `k`-th variable in `dst`.
# The polynomial `p` may only involve the variables in `src` and both rings must be ordered lexicographically.
# We sort the terms ourselves, since AA's `sort_terms!` is very slow for `Generic.MPoly` with many variables.
function __map_vars(R::MPolyRing, p::MPolyRingElem, src::AbstractVector{Int}, dst::AbstractVector{Int})
  perm = sortperm(dst) # variables with smaller index are more significant
  K = __exponent_matrix(p, src[perm])
  dst_sorted = dst[perm]
  z = zero(R)
  fit!(z, length(p))
  e = zeros(Int, ngens(R))
  for (s, t) in enumerate(sortperm(eachcol(K); rev = true))
    for i in eachindex(dst_sorted)
      e[dst_sorted[i]] = K[i, t]
    end
    setcoeff!(z, s, deepcopy(coeff(p, t))) # for `Generic.MPoly`, `coeff` returns the stored coefficient itself
    set_exponent_vector!(z, s, e)
  end
  return z
end

# Forward mapping: ActionPolyRingElem -> MPolyRingElem
function (conv::__AlgebraicConversionData{T})(p::ActionPolyRingElem{T}) where {T <: RingElement}
  @req parent(p) === conv.apr "Parent mismatch: The polynomial does not belong to the action polynomial ring of the conversion data"
  m = __inner_poly(p)
  @req issubset(__occurring_var_idxs(m), conv.var_idxs) "The action polynomial contains variables not present in the conversion data"
  return __map_vars(conv.mpr, m, conv.var_idxs, 1:ngens(conv.mpr))
end

# Backward mapping: MPolyRingElem -> ActionPolyRingElem
function (conv::__AlgebraicConversionData{T})(p::MPolyRingElem{T}) where {T <: RingElement}
  @req parent(p) === conv.mpr "Parent mismatch: The polynomial does not belong to the algebraic ring of the conversion data"
  return conv.apr(__map_vars(base_ring(base_ring(conv.apr)), p, 1:ngens(conv.mpr), conv.var_idxs))
end

(conv::__AlgebraicConversionData{T})(F::AbstractVector{<:ActionPolyRingElem{T}}) where {T <: RingElement} = conv.(F)
(conv::__AlgebraicConversionData{T})(F::AbstractVector{<:MPolyRingElem{T}}) where {T <: RingElement} = conv.(F)

###############################################################################
#
#  IO
#
###############################################################################

function Base.show(io::IO, ::MIME"text/plain", conv::__AlgebraicConversionData)
  io = pretty(io)
  print(io, "Conversion data for ", Lowercase(), conv.apr, " involving variables:\n", Indent())
  join(io, sort(collect(conv.supported_vars); rev = true), ", ")
  print(io, Dedent())
end

function Base.show(io::IO, conv::__AlgebraicConversionData)
  io = pretty(io)
  print(io, "Conversion data")
  is_terse(io) || print(io, " for ", Lowercase(), conv.apr)
end
