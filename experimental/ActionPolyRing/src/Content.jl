###############################################################################
#
#  Construction
#
###############################################################################

##### Algebras #####

# Construct the action polynomial ring of type `PolyT` and return it together with its jet variables with jet `[0, ..., 0]`.
function __action_polynomial_ring(::Type{PolyT}, R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int},
                                  action_maps::Vector{<:ActionMap}; kwargs...) where {PolyT <: ActionPolyRing}
  if action_indeterminates isa Int
    @req action_indeterminates >= 1 "The number of action indeterminates must be positive"
    return __action_polynomial_ring(PolyT, R, [Symbol('u', i) for i in 1:action_indeterminates], action_maps; kwargs...)
  end
  apr = PolyT{elem_type(R)}(R, Symbol.(action_indeterminates), action_maps)
  set_ranking!(apr; kwargs...)
  jet_idxs = [(i, zeros(Int, n_action_maps(apr))) for i in 1:n_action_indeterminates(apr)]
  return (apr, deepcopy.(__add_new_jetvar!(apr, jet_idxs)))
end

### Trivial difference ###
@doc raw"""
    difference_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, n_action_maps::Int) -> Tuple{DifferencePolyRing, Vector{DifferencePolyRingElem}}

Construct the difference polynomial ring over the coefficient ring `R` with the given action indeterminates that is equipped with `n_action_maps`-many trivial shift operators,
i.e. they are the identity map on `R`.

- If `action_indeterminates` is a vector of variable names (symbols, strings or characters), those names are used.
- If it is an integer `m`, the symbols `u1, …, um` are generated automatically.

In both cases, the jet variables that are initially available are those with jet `[0,…,0]`, one for each action indeterminate.

This method returns a tuple `(dpr, gens)` where `dpr` is the resulting difference polynomial ring and `gens` is the
vector of initial jet variables.

This constructor also accepts all keyword arguments of [`set_ranking!`](@ref) to control the ranking.

# Examples

```jldoctest
julia> R, variablesR = difference_polynomial_ring(QQ, 3, 4)
(Difference polynomial ring in 3 action indeterminates over QQ, DifferencePolyRingElem{QQFieldElem}[u1[0,0,0,0], u2[0,0,0,0], u3[0,0,0,0]])

julia> R
Difference polynomial ring in 3 action indeterminates u1, u2, u3
with 4 commuting endomorphisms
  over rational field

julia> variablesR
3-element Vector{DifferencePolyRingElem{QQFieldElem}}:
 u1[0,0,0,0]
 u2[0,0,0,0]
 u3[0,0,0,0]

julia> S, variablesS = difference_polynomial_ring(QQ, [:a, :b, :c], 4)
(Difference polynomial ring in 3 action indeterminates over QQ, DifferencePolyRingElem{QQFieldElem}[a[0,0,0,0], b[0,0,0,0], c[0,0,0,0]])

julia> S
Difference polynomial ring in 3 action indeterminates a, b, c
with 4 commuting endomorphisms
  over rational field

julia> variablesS
3-element Vector{DifferencePolyRingElem{QQFieldElem}}:
 a[0,0,0,0]
 b[0,0,0,0]
 c[0,0,0,0]
```
"""
function difference_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, n_action_maps::Int; kwargs...)
  return __action_polynomial_ring(DifferencePolyRing, R, action_indeterminates, [action_shift(R) for _ in 1:n_action_maps]; kwargs...)
end

@doc raw"""
    difference_polynomial_ring(R::Ring, x::VarName, n_action_maps::Int) -> Tuple{DifferencePolyRing, DifferencePolyRingElem}

This constructor behaves exactly like [`difference_polynomial_ring`](@ref difference_polynomial_ring(R::Ring, n_action_indeterminates::Int, n_action_maps::Int; kwargs...))
but only allows for one action indeterminate `x` instead of a vector of these. Consequently, this method returns the tuple `(dpr, x[0,…,0])` where `dpr` is the resulting
difference polynomial ring.

# Examples

This constructor is preferred when one only wants to have one action indeterminate:
```jldoctest
julia> R, x = difference_polynomial_ring(ZZ, :x, 2)
(Difference polynomial ring in 1 action indeterminate over ZZ, x[0,0])

julia> x
x[0,0]
```
If we instead construct this ring by passing the single action indeterminate as a vector, the variable x does not behave as intended:
```jldoctest
julia> R, x = difference_polynomial_ring(ZZ, [:x], 2)
(Difference polynomial ring in 1 action indeterminate over ZZ, DifferencePolyRingElem{ZZRingElem}[x[0,0]])

julia> x
1-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 x[0,0]
```
"""
function difference_polynomial_ring(R::Ring, action_indeterminate::VarName, n_action_maps::Int; kwargs...)
  tmp = difference_polynomial_ring(R, [action_indeterminate], n_action_maps; kwargs...)
  return (tmp[1], tmp[2][1])
end

### Nontrivial difference  ###
@doc raw"""
    difference_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, action_maps::Vector{<:ActionShift}; kwargs...) -> Tuple{DifferencePolyRing, Vector{DifferencePolyRingElem}}

This constructor behaves exactly like and comes with the same features as [`difference_polynomial_ring`](@ref difference_polynomial_ring(R::Ring, n_action_indeterminates::Int, n_action_maps::Int; kwargs...))
but additionally allows the user to pass a custom vector of shift operators `action_maps`. In particular, this constructor allows for nontrivial shift operators.

# Examples
```jldoctest
julia> S, x = polynomial_ring(QQ, :x);

julia> nontrivial_shifts = action_shift.([hom(S, S, x + 1), hom(S, S, x + 2)])
2-element Vector{Oscar.NontrivialActionShift{QQPolyRing}}:
 Shift operator on S
 Shift operator on S

julia> dpr, (u, v) = difference_polynomial_ring(S, [:u, :v], nontrivial_shifts)
(Difference polynomial ring in 2 action indeterminates over S, DifferencePolyRingElem{QQPolyRingElem}[u[0,0], v[0,0]])
```
"""
function difference_polynomial_ring(R::D, action_indeterminates::Union{AbstractVector{<:VarName}, Int},
                                    action_maps::Vector{<:ActionShift{D}}; kwargs...) where {D <: Ring}
  return __action_polynomial_ring(DifferencePolyRing, R, action_indeterminates, action_maps; kwargs...)
end

@doc raw"""
    difference_polynomial_ring(R::Ring, action_indeterminate::VarName, action_maps::Vector{<:ActionShift}; kwargs...) -> Tuple{DifferencePolyRing, DifferencePolyRingElem}

This constructor behaves exactly like [`difference_polynomial_ring`](@ref difference_polynomial_ring(R::Ring, action_indeterminate::VarName, n_action_maps::Int; kwargs...)) in that
only a single action indeterminate is passed as a variable name but additionally allows the user to pass a custom vector of shift operators `action_maps`. In particular, this constructor allows
for nontrivial shift operators.
"""
function difference_polynomial_ring(R::D, action_indeterminate::VarName, action_maps::Vector{<:ActionShift{D}}; kwargs...) where {D <: Ring}
  tmp = difference_polynomial_ring(R, [action_indeterminate], action_maps; kwargs...)
  return (tmp[1], tmp[2][1])
end

### Trivial differential ###
@doc raw"""
    differential_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, n_action_maps::Int) -> Tuple{DifferentialPolyRing, Vector{DifferentialPolyRingElem}}

Construct the differential polynomial ring over the coefficient ring `R` with the given action indeterminates and
`n_action_maps`-many zero derivations.

- If `action_indeterminates` is a vector of variable names (symbols, strings or characters), those names are used.
- If it is an integer `m`, the symbols `u1, …, um` are generated automatically.

In both cases, the jet variables that are initially available are those with jet `[0,…,0]`, one for each action indeterminate.

This method returns a tuple `(dpr, gens)` where `dpr` is the resulting differential polynomial ring and `gens` is the
vector of initial jet variables.

This constructor also accepts all keyword arguments of [`set_ranking!`](@ref) to control the ranking.

# Examples

```jldoctest
julia> R, variablesR = differential_polynomial_ring(QQ, 3, 4)
(Differential polynomial ring in 3 action indeterminates over QQ, DifferentialPolyRingElem{QQFieldElem}[u1[0,0,0,0], u2[0,0,0,0], u3[0,0,0,0]])

julia> R
Differential polynomial ring in 3 action indeterminates u1, u2, u3
with 4 commuting derivations
  over rational field

julia> variablesR
3-element Vector{DifferentialPolyRingElem{QQFieldElem}}:
 u1[0,0,0,0]
 u2[0,0,0,0]
 u3[0,0,0,0]

julia> S, variablesS = differential_polynomial_ring(QQ, [:a, :b, :c], 4)
(Differential polynomial ring in 3 action indeterminates over QQ, DifferentialPolyRingElem{QQFieldElem}[a[0,0,0,0], b[0,0,0,0], c[0,0,0,0]])

julia> S
Differential polynomial ring in 3 action indeterminates a, b, c
with 4 commuting derivations
  over rational field

julia> variablesS
3-element Vector{DifferentialPolyRingElem{QQFieldElem}}:
 a[0,0,0,0]
 b[0,0,0,0]
 c[0,0,0,0]
```
"""
function differential_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, n_action_maps::Int; kwargs...)
  return __action_polynomial_ring(DifferentialPolyRing, R, action_indeterminates, [action_derivation(R) for _ in 1:n_action_maps]; kwargs...)
end

@doc raw"""
    differential_polynomial_ring(R::Ring, x::VarName, n_action_maps::Int) -> Tuple{DifferentialPolyRing, DifferentialPolyRingElem}

This constructor behaves exactly like [`differential_polynomial_ring`](@ref differential_polynomial_ring(R::Ring, n_action_indeterminates::Int, n_action_maps::Int; kwargs...))
but only allows for one action indeterminate `x` instead of a vector of these. Consequently, this method returns the tuple `(dpr, x[0,…,0])` where `dpr` is the resulting
differential polynomial ring.

# Examples

This constructor is preferred when one only wants to have one action indeterminate:
```jldoctest
julia> R, x = differential_polynomial_ring(ZZ, :x, 2)
(Differential polynomial ring in 1 action indeterminate over ZZ, x[0,0])

julia> x
x[0,0]
```
If we instead construct this ring by passing the single action indeterminate as a vector, the variable x does not behave as intended:
```jldoctest
julia> R, x = differential_polynomial_ring(ZZ, [:x], 2)
(Differential polynomial ring in 1 action indeterminate over ZZ, DifferentialPolyRingElem{ZZRingElem}[x[0,0]])

julia> x
1-element Vector{DifferentialPolyRingElem{ZZRingElem}}:
 x[0,0]
```
With only one derivation, this constructor yields an ordinary differential polynomial ring:
```jldoctest
julia> R, u = differential_polynomial_ring(QQ, :u, 1)
(Differential polynomial ring in 1 action indeterminate over QQ, u[0])

julia> R
Differential polynomial ring in 1 action indeterminate u
with 1 derivation
  over rational field
```
"""
function differential_polynomial_ring(R::Ring, action_indeterminate::VarName, n_action_maps::Int; kwargs...)
  tmp = differential_polynomial_ring(R, [action_indeterminate], n_action_maps; kwargs...)
  return (tmp[1], tmp[2][1])
end

### Nontrivial differential ###
@doc raw"""
    differential_polynomial_ring(R::Ring, action_indeterminates::Union{AbstractVector{<:VarName}, Int}, action_maps::Vector{<:ActionDerivation}; kwargs...) -> Tuple{DifferentialPolyRing, Vector{DifferentialPolyRingElem}}

This constructor behaves exactly like and comes with the same features as [`differential_polynomial_ring`](@ref differential_polynomial_ring(R::Ring, n_action_indeterminates::Int, n_action_maps::Int; kwargs...))
but additionally allows the user to pass a custom vector of derivations `action_maps`. In particular, this constructor allows for nontrivial derivations.

# Examples
```jldoctest
julia> S, (x, y) = polynomial_ring(QQ, [:x, :y]);

julia> nontrivial_derivations = action_derivation.([map_from_func(S, S, p -> derivative(p, x)), map_from_func(S, S, p -> derivative(p, y))])
2-element Vector{Oscar.NontrivialActionDerivation{QQMPolyRing}}:
 Derivation on S
 Derivation on S

julia> dpr, (u, v) = differential_polynomial_ring(S, [:u, :v], nontrivial_derivations)
(Differential polynomial ring in 2 action indeterminates over S, DifferentialPolyRingElem{QQMPolyRingElem}[u[0,0], v[0,0]])
```
"""
function differential_polynomial_ring(R::D, action_indeterminates::Union{AbstractVector{<:VarName}, Int},
                                      action_maps::Vector{<:ActionDerivation{D}}; kwargs...) where {D <: Ring}
  return __action_polynomial_ring(DifferentialPolyRing, R, action_indeterminates, action_maps; kwargs...)
end

@doc raw"""
    differential_polynomial_ring(R::Ring, action_indeterminate::VarName, action_maps::Vector{<:ActionDerivation}; kwargs...) -> Tuple{DifferentialPolyRing, DifferentialPolyRingElem}

This constructor behaves exactly like [`differential_polynomial_ring`](@ref differential_polynomial_ring(R::Ring, action_indeterminate::VarName, n_action_maps::Int; kwargs...)) in that
only a single action indeterminate is passed as a variable name but additionally allows the user to pass a custom vector of derivations `action_maps`. In particular, this constructor allows
for nontrivial derivations.
"""
function differential_polynomial_ring(R::D, action_indeterminate::VarName, action_maps::Vector{<:ActionDerivation{D}}; kwargs...) where {D <: Ring}
  tmp = differential_polynomial_ring(R, [action_indeterminate], action_maps; kwargs...)
  return (tmp[1], tmp[2][1])
end

##### Elements #####

### generic ###
(apr::ActionPolyRing)() = elem_type(apr)(apr)
(apr::ActionPolyRing{T})(upre::AbstractAlgebra.UniversalPolyRingElem{T}) where {T} = elem_type(apr)(apr, upre)
(apr::ActionPolyRing)(a::T) where {T<:RingElement} = apr(base_ring(apr)(a))

function (apr::ActionPolyRing{T})(a::ActionPolyRingElem{T}) where {T}
  @req parent(a) === apr "Wrong parent"
  return a
end

###############################################################################
#
#  Basic ring functionality
#
###############################################################################

### Difference ###
elem_type(::Type{DifferencePolyRing{T}}) where {T} = DifferencePolyRingElem{T}
parent_type(::Type{DifferencePolyRingElem{T}}) where {T} = DifferencePolyRing{T}

### Differential ###
elem_type(::Type{DifferentialPolyRing{T}}) where {T} = DifferentialPolyRingElem{T}
parent_type(::Type{DifferentialPolyRingElem{T}}) where {T} = DifferentialPolyRing{T}

### generic ###
function Base.deepcopy_internal(apre::ActionPolyRingElem, dict::IdDict)
  # Avoid deepcopying the parent as it may refer back to it in one of its dictionaries
  pp = deepcopy_internal(data(apre), dict)
  return typeof(apre)(parent(apre), pp)
end

is_domain_type(::Type{<:ActionPolyRingElem{T}}) where {T} = is_domain_type(T)
is_exact_type(::Type{<:ActionPolyRingElem{T}}) where {T} = is_exact_type(T)

@doc raw"""
    zero(A::ActionPolyRing)

Return the zero element of the action polynomial ring `A`.
"""
zero(apr::ActionPolyRing) = apr()

@doc raw"""
    one(A::ActionPolyRing)

Return the multiplicative identity of the action polynomial ring `A`.
"""
one(apr::ActionPolyRing) = apr(one(base_ring(apr)))

base_ring_type(::Type{<:ActionPolyRing{T}}) where {T} = universal_poly_ring_type(T)

coefficient_ring_type(::Type{<:ActionPolyRing{T}}) where {T} = parent_type(T)

is_square(apre::ActionPolyRingElem) = is_square(data(apre))

Base.sqrt(apre::ActionPolyRingElem; check::Bool = true) = parent(apre)(sqrt(data(apre); check = check))

is_irreducible(apre::ActionPolyRingElem) = is_irreducible(data(apre))

is_unit(apre::ActionPolyRingElem) = is_unit(data(apre))

# The jet variables are ordinary variables of the inner polynomial ring, so zero divisors and annihilators are the same there
is_zero_divisor(apre::ActionPolyRingElem) = is_zero_divisor(__inner_poly(apre))

function is_zero_divisor_with_annihilator(apre::ActionPolyRingElem)
  flag, h = is_zero_divisor_with_annihilator(__inner_poly(apre))
  return flag, parent(apre)(h)
end

characteristic(apr::ActionPolyRing) = characteristic(base_ring(apr))

###############################################################################
#
#  Factorisation
#
###############################################################################

function __wrap_factorization_apr(f::Fac{<:UniversalPolyRingElem}, apr::ActionPolyRing)
  D = Dict{elem_type(apr), Int}(apr(fact) => expo for (fact, expo) in f)
  return Fac(apr(unit(f)), D)
end

factor_squarefree(apr::ActionPolyRingElem) = __wrap_factorization_apr(factor_squarefree(data(apr)), parent(apr))

factor(apr::ActionPolyRingElem) = __wrap_factorization_apr(factor(data(apr)), parent(apr))

###############################################################################
#
#  Field access and related stuff
#
###############################################################################

##### Rings #####

coefficient_ring(apr::ActionPolyRing) = coefficient_ring(base_ring(apr))

@doc raw"""
    n_action_indeterminates(A::ActionPolyRing) -> Int

Return the number of action indeterminates of the action polynomial ring `A`.
"""
n_action_indeterminates(apr::ActionPolyRing) = length(action_indeterminates(apr))

@doc raw"""
    action_indeterminates(A::ActionPolyRing) -> Vector{Symbol}

Return the action indeterminates of the action polynomial ring `A` as a vector.
"""
action_indeterminates(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.action_indeterminates

@doc raw"""
    n_action_maps(A::ActionPolyRing) -> Int

Return the number of action maps of the action polynomial ring `A`.
"""
n_action_maps(apr::ActionPolyRing) = length(action_maps(apr))

@doc raw"""
    action_maps(A::ActionPolyRing) -> Vector{ActionMap}

Return the action maps of the action polynomial ring `A` as a vector.
"""
action_maps(A::ActionPolyRing)

action_maps(dpr::DifferencePolyRing) = dpr.action_maps::Vector{Union{TrivialActionShift{coefficient_ring_type(dpr)}, NontrivialActionShift{coefficient_ring_type(dpr)}}}
action_maps(dpr::DifferentialPolyRing) = dpr.action_maps::Vector{Union{TrivialActionDerivation{coefficient_ring_type(dpr)}, NontrivialActionDerivation{coefficient_ring_type(dpr)}}}

@doc raw"""
    action_map(A::ActionPolyRing, i::Int) -> ActionMap

Return the `i`-th action map of the action polynomial ring `A`.
"""
action_map(apr::ActionPolyRing, i::Int) = action_maps(apr)[i]

##### Elements #####

parent(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem}) = dpre.parent

###############################################################################
#
#  Basic polynomial functionality
#
###############################################################################

@doc raw"""
    coeff(p::ActionPolyRingElem, i::Int)

Return the coefficient of the `i`-th term of `p`.
"""
coeff(apre::ActionPolyRingElem, i::Int) = coeff(data(apre), __perm_for_sort_poly(apre)[i])

@doc raw"""
    exponent_vector(p::ActionPolyRingElem, i::Int)

Return the exponent vector of the `i`-th term of `p`.
"""
function exponent_vector(apre::ActionPolyRingElem, i::Int)
  v = exponent_vector(data(apre), __perm_for_sort_poly(apre)[i])
  perm = __perm_for_sort(parent(apre))
  L = length(perm)

  return (length(v) == L) ? v[perm] : vcat(v, zeros(Int, L - length(v)))[perm]
end

@doc raw"""
    monomial(p::ActionPolyRingElem, i::Int)

Return the `i`-th monomial of `p`.
"""
monomial(apre::ActionPolyRingElem, i::Int) = parent(apre)(monomial(data(apre), __perm_for_sort_poly(apre)[i]))

@doc raw"""
    term(p::ActionPolyRingElem, i::Int)

Return the `i`-th term of `p`.
"""
term(apre::ActionPolyRingElem, i::Int) = parent(apre)(term(data(apre), __perm_for_sort_poly(apre)[i]))

@doc raw"""
    is_monomial(p::ActionPolyRingElem)

Return `true` if `p` is a monomial and `false` otherwise.
"""
is_monomial(apre::ActionPolyRingElem) = is_monomial(data(apre))

@doc raw"""
    is_term(p::ActionPolyRingElem)

Return `true` if `p` is a term, i.e. a non-zero multiple of a monomial, and `false` otherwise.
"""
is_term(apre::ActionPolyRingElem) = is_term(data(apre))

@doc raw"""
    length(p::ActionPolyRingElem) -> Int

Return the length of `p`, i.e. the number of terms of `p`.
"""
length(apre::ActionPolyRingElem) = length(data(apre))

@doc raw"""
    total_degree(p::ActionPolyRingElem) -> Int

Return the total degree of `p`.
"""
total_degree(apre::ActionPolyRingElem) = total_degree(data(apre))

@doc raw"""
    degree(p::ActionPolyRingElem, i::Int, jet::Vector{Int}) -> Int

Return the degree of the polynomial `p` in the jet variable specified by `i` and `jet`. If this jet variable
is valid but still untracked, return $0$. If `p` is zero, return $-1$.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.
"""
function degree(apre::ActionPolyRingElem, i::Int, jet::Vector{Int})
  apr = parent(apre)
  @req __is_valid_jet(apr, i, jet) "Invalid jet variable"
  if is_zero(apre)
    return -1
  end
  jtu = __jtu_idx(apr)
  if haskey(jtu, (i, jet))
    return degree(data(apre), jtu[(i, jet)])
  end
  return 0
end

degree(apre::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = degree(apre, __checked_vtj(apre, var))

degree(apre::ActionPolyRingElem, jet_idx::Tuple{Int, Vector{Int}}) = degree(apre, jet_idx...)

@doc raw"""
    degree(p::ActionPolyRingElem, i::Int)

Return the degree of the polynomial `p` in the `i`-th largest of the currently tracked jet variables.
The index of the jet variable may also be passed as a tuple. Alternatively, the jet variable may be passed right
away instead of its index.
"""
degree(apre::ActionPolyRingElem, i::Int) = degree(apre, gen(parent(apre), i))

@doc raw"""
    degrees(p::ActionPolyRingElem)

Return an array of the degrees of the polynomial `p` in terms of each jet variable. The jet variables are sorted with
respect to the ranking of the action polynomial ring containing `p`, leading with the largest variable.
"""
degrees(apre::ActionPolyRingElem) = [degree(apre, i) for i in 1:ngens(parent(apre))]

@doc raw"""
    is_constant(p::ActionPolyRingElem)

Return `true` if `p` is a degree zero polynomial or the zero polynomial, i.e. a constant polynomial.
"""
is_constant(apre::ActionPolyRingElem) = is_constant(data(apre))

@doc raw"""
    vars(p::ActionPolyRingElem; sorted::Bool = true)

Return the jet variables actually occurring in `p` as a vector.
If `sorted` is `true` (the default), the jet variables are sorted with respect to the
ranking of the action polynomial ring containing `p`, leading with the largest jet variable.
"""
function vars(apre::ActionPolyRingElem; sorted::Bool = true)
  apr = parent(apre)
  sorted || return apr.(vars(data(apre)))
  upr = base_ring(apr)
  return [apr(gen(upr, k)) for k in __sorted_var_upoly_idxs(apre)]
end

@doc raw"""
    is_gen(p::ActionPolyRingElem)

Return true if `p` is a jet variable in an action polynomial ring.
"""
is_gen(apre::ActionPolyRingElem) = is_gen(data(apre))

@doc raw"""
    gen(A::ActionPolyRing, i::Int, jet::Vector{Int})

Return the jet variable of the action polynomial ring `A` specified by `i` and `jet`. If this jet variable was untracked,
it is tracked afterwards. The jet variable may also be specified by a tuple, see [Specifying jet variables](@ref specifying_jet_variables).
Additionally, the jet variable may also be specified by an integer but the corresponding method [`gen(A::ActionPolyRing, i::Int)`](@ref)
slightly differs in its functionality, as it cannot create new jet variables.

# Examples

```jldoctest
julia> dpr = differential_polynomial_ring(ZZ, [:a, :b, :c], 4)[1]; gen(dpr, 1, [3,1,0,0])
a[3,1,0,0]

julia> gen(dpr, (1, [3,2,0,0]))
a[3,2,0,0]

julia> gens(dpr)
5-element Vector{DifferentialPolyRingElem{ZZRingElem}}:
 a[3,2,0,0]
 a[3,1,0,0]
 a[0,0,0,0]
 b[0,0,0,0]
 c[0,0,0,0]
```
"""
function gen(apr::ActionPolyRing, i::Int, jet::Vector{Int})
  @req __is_valid_jet(apr, i, jet) "invalid jet variable"
  if !haskey(__jtu_idx(apr), (i, jet))
    __add_new_jetvar!(apr, i, jet)
  end
  return __jtv(apr, (i, jet))
end

gen(apr::ActionPolyRing, jet_idx::Tuple{Int, Vector{Int}}) = gen(apr, jet_idx...)

@doc raw"""
    gen(A::ActionPolyRing, i::Int)

Among the currently tracked jet variables of `A`, return the `i`-th largest one.

# Examples

```jldoctest
julia> dpr = difference_polynomial_ring(ZZ, [:a, :b, :c], 4)[1]; gen(dpr, 2)
b[0,0,0,0]

julia> set_ranking!(dpr; partition = [[0,1,1],[1,0,0]]); gen(dpr, 2)
c[0,0,0,0]
```
"""
gen(apr::ActionPolyRing, i::Int) = apr(gen(base_ring(apr), __perm_for_sort(apr)[i]))

@doc raw"""
    gens(A::ActionPolyRing, jet_idxs::Vector{Tuple{Int, Vector{Int}}})

Return the jet variables of the action polynomial ring `A` specified by the entries of `jet_idxs` as
a vector and track all new jet variables.

# Examples

```jldoctest
julia> dpr = differential_polynomial_ring(ZZ, [:a, :b, :c], 4)[1]; gens(dpr, [(1, [3,1,0,0]), (1, [3,2,0,0])])
2-element Vector{DifferentialPolyRingElem{ZZRingElem}}:
 a[3,1,0,0]
 a[3,2,0,0]

julia> gens(dpr)
5-element Vector{DifferentialPolyRingElem{ZZRingElem}}:
 a[3,2,0,0]
 a[3,1,0,0]
 a[0,0,0,0]
 b[0,0,0,0]
 c[0,0,0,0]
```
"""
gens(apr::ActionPolyRing, jet_idxs::Vector{Tuple{Int, Vector{Int}}}) = [gen(apr, jet_idx) for jet_idx in jet_idxs]

@doc raw"""
    gens(A::ActionPolyRing)

Return the currently tracked jet variables of the action polynomial ring `A` as a vector. The jet variables are
sorted with respect to the ranking of `A`, leading with the largest jet variable.

# Examples

```jldoctest
julia> dpr = difference_polynomial_ring(ZZ, [:a, :b, :c], 4)[1]; gens(dpr)
3-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 a[0,0,0,0]
 b[0,0,0,0]
 c[0,0,0,0]

julia> set_ranking!(dpr; partition = [[0,1,1],[1,0,0]]); gens(dpr)
3-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 b[0,0,0,0]
 c[0,0,0,0]
 a[0,0,0,0]

julia> gens(dpr, [(1, [1,1,1,1]), (2, [1,1,1,1])]);

julia> gens(dpr)
5-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 b[1,1,1,1]
 b[0,0,0,0]
 c[0,0,0,0]
 a[1,1,1,1]
 a[0,0,0,0]
```
"""
function gens(apr::ActionPolyRing)
  upr = base_ring(apr)
  return [apr(gen(upr, k)) for k in __perm_for_sort(apr)]
end

number_of_generators(apr::ActionPolyRing) = number_of_generators(base_ring(apr))

number_of_variables(apr::ActionPolyRing) = number_of_variables(base_ring(apr))

@doc raw"""
    getindex(A::ActionPolyRing, i::Int, jet::Vector{Int})

Alias for [`gen(A, i, jet)`](@ref gen(A::ActionPolyRing, i::Int, jet::Vector{Int})).
"""
getindex(apr::ActionPolyRing, i::Int, jet::Vector{Int}) = gen(apr, i, jet)

getindex(apr::ActionPolyRing, jet_idx::Tuple{Int, Vector{Int}}) = gen(apr, jet_idx...)

@doc raw"""
    getindex(var::ActionPolyRingElem, index_shift::Int...)

Given the jet variable `var`, return the jet variable with jet shifted by `index_shift`.

# Examples

```jldoctest
julia> R, u = difference_polynomial_ring(QQ, :u, 2);

julia> u[0,0]
u[0,0]

julia> u_45 = u[4,5]
u[4,5]

julia> u_45[1,0]
u[5,5]

julia> u_45[-3, -2]
u[1,3]
```
"""
function getindex(var::ActionPolyRingElem, index_shift::Int...)
  apr = parent(var)
  @req length(index_shift) == n_action_maps(apr) "Expected $(n_action_maps(apr)) indices, got $(length(index_shift))"
  @req is_gen(var) "Not a jet variable"
  i, jet = __vtj(var)
  return gen(apr, i, jet .+ index_shift)
end

@doc raw"""
    var_index(p::ActionPolyRingElem)

Return the integer `i` such that `p` is the `i`-th largest currently tracked jet variable. If `p` is not a jet variable an exception is raised.
"""
function var_index(x::ActionPolyRingElem)
  @req is_gen(x) "Not a jet variable in var_index"
  return findfirst(==(__upoly_idx(x)), __perm_for_sort(parent(x)))
end

@doc raw"""
    constant_coefficient(p::ActionPolyRingElem{T}) -> T

Return the constant coefficient of `p`. Does not throw an error for the zero polynomial like [`trailing_coefficient`](@ref trailing_coefficient(apre::ActionPolyRingElem)).
"""
constant_coefficient(apre::ActionPolyRingElem) = constant_coefficient(data(apre))

@doc raw"""
    leading_coefficient(p::ActionPolyRingElem{T}) -> T

Return the leading coefficient of the polynomial `p`, i.e. the coefficient of the first (with respect to the ranking of the action polynomial ring containing it) nonzero term.
"""
function leading_coefficient(apre::ActionPolyRingElem{T}) where {T}
  @req length(apre) > 0 "The zero polynomial has no leading coefficient"
  return coeff(apre, 1)
end

@doc raw"""
    leading_monomial(p::ActionPolyRingElem)

Return the leading monomial of the polynomial `p` with respect to the ranking of the action polynomial ring containing it.
"""
function leading_monomial(apre::ActionPolyRingElem)
  @req length(apre) > 0 "The zero polynomial has no leading monomial"
  return monomial(apre, 1)
end

@doc raw"""
    leading_term(p::ActionPolyRingElem)

Return the leading term of the polynomial `p` with respect to the ranking of the action polynomial ring containing it.
"""
function leading_term(apre::ActionPolyRingElem)
  @req length(apre) > 0 "The zero polynomial has no leading term"
  return term(apre, 1)
end

@doc raw"""
    trailing_coefficient(p::ActionPolyRingElem{T}) -> T

Return the trailing coefficient of the polynomial `p`, i.e. the coefficient of the last (with respect to the ranking
of the action polynomial ring containing it) nonzero term. An exception is raised if `p` is zero.
"""
function trailing_coefficient(apre::ActionPolyRingElem{T}) where {T}
  len = length(apre)
  @req len > 0 "The zero polynomial has no trailing coefficient"
  return coeff(apre, len)
end

@doc raw"""
    trailing_monomial(p::ActionPolyRingElem)

Return the trailing monomial of the polynomial `p` with respect to the ranking of the action polynomial ring containing it.
"""
function trailing_monomial(apre::ActionPolyRingElem)
  len = length(apre)
  @req len > 0 "The zero polynomial has no trailing monomial"
  return monomial(apre, len)
end

@doc raw"""
    trailing_term(p::ActionPolyRingElem)

Return the trailing term of the polynomial `p` with respect to the ranking of the action polynomial ring containing it.
"""
function trailing_term(apre::ActionPolyRingElem)
  len = length(apre)
  @req len > 0 "The zero polynomial has no trailing term"
  return term(apre, len)
end

@doc raw"""
    tail(p::ActionPolyRingElem)

Return the tail of `p`, i.e. `p` without its leading term with respect to the ranking of the action polynomial ring containing it.
An exception is raised if `p` is zero.
"""
tail(apre::ActionPolyRingElem) = apre - leading_term(apre)

derivative(apre::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = derivative(apre, __checked_vtj(apre, var))

@doc raw"""
    derivative(p::ActionPolyRingElem, i::Int, jet::Vector{Int})

Return the derivative of `p` with respect to the jet variable specified by `i` and `jet`.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.
"""
function derivative(apre::ActionPolyRingElem, i::Int, jet::Vector{Int})
  apr = parent(apre)
  @req __is_valid_jet(apr, i, jet) "Invalid jet variable"
  jtu = __jtu_idx(apr)
  if haskey(jtu, (i, jet))
    return apr(derivative(data(apre), jtu[(i, jet)]))
  end
  return zero(apr)
end

derivative(apre::ActionPolyRingElem, jet_idx::Tuple{Int, Vector{Int}}) = derivative(apre, jet_idx...)
derivative(apre::ActionPolyRingElem, i::Int) = derivative(apre, gen(parent(apre), i))

@doc raw"""
    separant(p::DifferentialPolyRingElem) -> DifferentialPolyRingElem

Return the separant of `p` which is the formal derivative of `p` with respect to its leader.
If `p` is a constant, then `p` itself is returned.
"""
function separant(dpre::DifferentialPolyRingElem)
  is_constant(dpre) && return deepcopy(dpre)
  return derivative(dpre, leader(dpre))
end

###############################################################################
#
#  Action polynomial functionality
#
###############################################################################

@doc raw"""
    apply_action(p::DifferencePolyRingElem, i::Int)

Apply the `i`-th shift operator to the difference polynomial `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = difference_polynomial_ring(ZZ, [:a, :b, :c], 2); f = -2*a*b + 3*a*b^2;

julia> apply_action(3*a, 1)
3*a[1,0]

julia> apply_action(3*a, 2)
3*a[0,1]

julia> apply_action(f, 1)
(3*b[1,0]^2 - 2*b[1,0])*a[1,0]

julia> apply_action(f, 2)
(3*b[0,1]^2 - 2*b[0,1])*a[0,1]
```
"""
function apply_action(dpre::DifferencePolyRingElem{T}, i::Int) where {T}
  dpr = parent(dpre)
  @req i in 1:n_action_maps(dpr) "index out of range"
  return apply_action(dpre, [k == i ? 1 : 0 for k in 1:n_action_maps(dpr)])
end

@doc raw"""
    apply_action(p::DifferentialPolyRingElem, i::Int)

Apply the `i`-th derivation to the differential polynomial `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = differential_polynomial_ring(ZZ, [:a, :b, :c], 2); f = -2*a*b + 3*a*b^2;

julia> apply_action(3*a, 1)
3*a[1,0]

julia> apply_action(3*a, 2)
3*a[0,1]

julia> apply_action(f, 1)
(3*b[0,0]^2 - 2*b[0,0])*a[1,0] + 6*b[1,0]*a[0,0]*b[0,0] - 2*b[1,0]*a[0,0]

julia> apply_action(f, 2)
(3*b[0,0]^2 - 2*b[0,0])*a[0,1] + 6*b[0,1]*a[0,0]*b[0,0] - 2*b[0,1]*a[0,0]
```
"""
function apply_action(dpre::DifferentialPolyRingElem{T}, i::Int) where {T}
  dpr = parent(dpre)
  @req i in 1:n_action_maps(dpr) "index out of range"

  is_zero(dpre) && return zero(dpr)

  old_to_new_pos = __add_shifted_jetvars!(dpre, [k == i ? 1 : 0 for k in 1:n_action_maps(dpr)])

  upr = base_ring(dpr)
  upre = data(dpre)
  C = MPolyBuildCtx(upr)

  ith_deriv = action_map(dpr, i)

  for term in terms(upre)
    coeff_t = coeff(term, 1)
    ev = append!(exponent_vector(term, 1), fill(0, ngens(upr) - length(exponent_vector(term, 1))))

    # Leibniz rule 1/2: D_i(c) * M
    d_coeff = ith_deriv(coeff_t)
    if !is_zero(d_coeff)
      push_term!(C, d_coeff, ev)
    end

    # Leibniz rule 2/2: c * D_i(M)
    for var_pos in findall(!is_zero, ev)
      exp = ev[var_pos]
      shifted_var_pos = old_to_new_pos[var_pos]

      new_exp_vec = copy(ev)
      new_exp_vec[var_pos] -= 1
      new_exp_vec[shifted_var_pos] += 1

      push_term!(C, coeff_t * exp, new_exp_vec)
    end
  end
  return dpr(finish(C))
end

@doc raw"""
    apply_action(p::DifferencePolyRingElem, d::Vector{Int})

Successively apply the `i`-th shift operator `d[i]`-times to the difference polynomial `p`, where $i = 1, \ldots, \mathrm{length}(d)$.
"""
function apply_action(dpre::DifferencePolyRingElem{T}, d::Vector{Int}) where {T}
  dpr = parent(dpre)
  @req length(d) == n_action_maps(dpr) && all(>=(0), d) "Invalid vector of multiplicities"

  is_zero(d) && return deepcopy(dpre)

  old_to_new_pos = __add_shifted_jetvars!(dpre, d)

  upr = base_ring(dpr)
  upre = data(dpre)
  C = MPolyBuildCtx(upr)

  maps = action_maps(dpr)

  for term in terms(upre)
    coeff_t = coeff(term, 1)

    for k in 1:length(d)
      for _ in 1:d[k]
        coeff_t = maps[k](coeff_t)
      end
    end

    ev = append!(exponent_vector(term, 1), fill(0, ngens(upr) - length(exponent_vector(term, 1))))
    new_exp_vec = fill(0, length(ev))

    for var_pos in findall(!is_zero, ev)
      shifted_var_pos = old_to_new_pos[var_pos]

      new_exp_vec[shifted_var_pos] = ev[var_pos]
    end

    push_term!(C, coeff_t, new_exp_vec)
  end
  return dpr(finish(C))
end

@doc raw"""
    apply_action(p::DifferentialPolyRingElem, d::Vector{Int})

Successively apply the `i`-th derivation `d[i]`-times to the differential polynomial `p`, where $i = 1, \ldots, \mathrm{length}(d)$.
"""
function apply_action(dpre::DifferentialPolyRingElem{T}, d::Vector{Int}) where {T}
  len = length(d)
  @req len == n_action_maps(parent(dpre)) && all(>=(0), d) "Invalid vector of multiplicities"
  is_zero(d) && return deepcopy(dpre)
  res = dpre
  for i in 1:len
    for _ in 1:d[i]
      res = apply_action(res, i)
    end
  end
  return res
end

@doc raw"""
    initial(p::ActionPolyRingElem)

Return the initial of the polynomial `p`, i.e. the leading coefficient of `p` regarded as a univariate polynomial in its leader.
If `p` is a nonzero constant, `p` itself is returned. If `p` is the zero polynomial, an error is raised.
"""
function initial(apre::ActionPolyRingElem)
  @req !is_zero(apre) "The zero polynomial has no initial"
  is_constant(apre) && return deepcopy(apre)
  return univariate_leading_coefficient(apre, leader(apre))
end

@doc raw"""
    leader(p::ActionPolyRingElem)

Return the leader of the polynomial `p`, that is the largest jet variable with respect to the ranking of `parent(p)`. If `p` is a
nonzero constant, then the multiplicative identity of `parent(p)` is returned. If `p` is the zero polynomial, an error is raised.
"""
function leader(apre::ActionPolyRingElem)
  @req !is_zero(apre) "The zero polynomial has no leader"
  is_constant(apre) && return one(apre)
  apr = parent(apre)
  return apr(gen(base_ring(apr), first(__sorted_var_upoly_idxs(apre))))
end

###############################################################################
#
#  Pseudo-division, discriminant and resultant
#
###############################################################################

@doc raw"""
    pseudorem(p::PolyT, q::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem} -> PolyT

Return the algebraic pseudo-remainder `r` of `p` divided by `q` with respect to the jet variable `v` specified by `i` and
`jet`, i.e. `lc(q)^k * p = s * q + r` with `degree(r, v) < degree(q, v)` for some `s`, where
`k = max(degree(p, v) - degree(q, v) + 1, 0)` and `lc(q)` is the leading coefficient of `q` regarded as a univariate
polynomial in `v`. If no jet variable is specified then division is performed with respect to the leader of `q`, even
allowing `q` to be a nonzero constant. If `q` is zero, a `DivideError` is thrown.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.

# Examples

```jldoctest pseudorem_example
julia> dpr, (x, y) = differential_polynomial_ring(QQ, [:x, :y], 1); p, q = (x^2 + y, y*x + 1)
(x[0]^2 + y[0], y[0]*x[0] + 1)

julia> pseudorem(p, q, x)
y[0]^3 + 1

julia> pseudorem(p, q, y)
x[0]^3 - 1
```
Note that in this example, the leader of `q` is `x`, so it need not be specified for pseudo-division with respect to `x`:
```jldoctest pseudorem_example
julia> leader(q) == x
true

julia> pseudorem(p, q)
y[0]^3 + 1
```
Finally, the pseudoremainder of any polynomial with respect to a non-zero constant is always zero.
```jldoctest pseudorem_example
julia> pseudorem(p, dpr(1))
0
```
"""
pseudorem(p::PolyT, q::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem} = __pseudodivrem(p, q, i, jet, false)[2]

pseudorem(p::PolyT, q::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = pseudorem(p, q, __checked_vtj(p, var))

pseudorem(p::PolyT, q::PolyT, jet_idx::Tuple{Int, Vector{Int}}) where {PolyT <: ActionPolyRingElem} = pseudorem(p, q, jet_idx...)
pseudorem(p::PolyT, q::PolyT, i::Int) where {PolyT <: ActionPolyRingElem} = pseudorem(p, q, gen(parent(p), i))

function pseudorem(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  is_zero(q) && throw(DivideError())
  is_constant(q) && return zero(q)
  return pseudorem(p, q, leader(q))
end

### with div ###

@doc raw"""
    pseudodivrem(p::PolyT, q::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem} -> Tuple{PolyT, PolyT}

Return the pair `(s, r)` where `s` is the pseudo-quotient and `r` is the pseudo-remainder of `p`
by `q` with respect to the jet variable `v` specified by `i` and `jet`, i.e. `lc(q)^k * p = s * q + r` with
`degree(r, v) < degree(q, v)`, where `k = max(degree(p, v) - degree(q, v) + 1, 0)` and `lc(q)` is the leading
coefficient of `q` regarded as a univariate polynomial in `v`. If no jet variable is specified then division is
performed with respect to the leader of `q`, even allowing `q` to be a nonzero constant. If `q` is zero, a
`DivideError` is thrown.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.

# Examples

```jldoctest pseudodivrem_example
julia> dpr, (x, y) = differential_polynomial_ring(QQ, [:x, :y], 1); p, q = (x^2 + y, y*x + 1)
(x[0]^2 + y[0], y[0]*x[0] + 1)

julia> pseudodivrem(p, q, x)
(y[0]*x[0] - 1, y[0]^3 + 1)

julia> y^2 * p == (y*x - 1) * q + (y^3 + 1)
true

julia> pseudodivrem(p, q, y)
(1, x[0]^3 - 1)

julia> x * p == 1 * q + (x^3 - 1)
true
```
Note that in this example, the leader of `q` is `x`, so it need not be specified for pseudo-division with respect to `x`:
```jldoctest pseudodivrem_example
julia> leader(q) == x
true

julia> pseudodivrem(p, q)
(y[0]*x[0] - 1, y[0]^3 + 1)
```
Finally, if the second argument is a non-zero constant and no jet variable is specified, then the pseudo-quotient is the
first argument and the pseudo-remainder is zero.
```jldoctest pseudodivrem_example
julia> pseudodivrem(p, dpr(2))
(x[0]^2 + y[0], 0)
```
"""
pseudodivrem(p::PolyT, q::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem} = __pseudodivrem(p, q, i, jet, true)

pseudodivrem(p::PolyT, q::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = pseudodivrem(p, q, __checked_vtj(p, var))

pseudodivrem(p::PolyT, q::PolyT, jet_idx::Tuple{Int, Vector{Int}}) where {PolyT <: ActionPolyRingElem} = pseudodivrem(p, q, jet_idx...)
pseudodivrem(p::PolyT, q::PolyT, i::Int) where {PolyT <: ActionPolyRingElem} = pseudodivrem(p, q, gen(parent(p), i))

function pseudodivrem(p::PolyT, q::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  is_zero(q) && throw(DivideError())

  is_constant(q) && return (deepcopy(p), zero(p))

  return pseudodivrem(p, q, leader(q))
end

# Returns the pseudo-quotient and the pseudo-remainder; the pseudo-quotient is only computed if with_quo is true.
# The inputs are not mutated and no jet variable is added to the ring.
function __pseudodivrem(p::PolyT, q::PolyT, i::Int, jet::Vector{Int}, with_quo::Bool) where {PolyT <: ActionPolyRingElem}
  check_parent(p, q)
  is_zero(q) && throw(DivideError())

  deg_q = degree(q, i, jet)
  deg_p = degree(p, i, jet)
  quo = zero(p)

  deg_p < deg_q && return (quo, deepcopy(p))
  deg_q == 0 && return ((with_quo ? p * q^deg_p : quo), zero(p))

  # positive degree ensures that the jet variable exists
  v = __jtv(parent(q), (i, jet))
  lc_q = univariate_leading_coefficient(q, i, jet)

  delta = deg_p - deg_q + 1
  actual_muls = 0
  rem = deepcopy(p)
  temp = zero(p)

  # In each step, the leading parts of lc_q * rem and term * q cancel. If lc_q has several terms, then it pays off
  # to omit them, i.e., to use q_tail instead of q and to remove the leading part of rem beforehand.
  omit_lead = length(lc_q) > 1
  q_tail = omit_lead ? q - lc_q * v^deg_q : q

  deg_rem = deg_p
  while deg_rem >= deg_q
    lc_rem = univariate_leading_coefficient(rem, i, jet)
    d = deg_rem - deg_q
    term = is_zero(d) ? lc_rem : lc_rem * v^d

    if omit_lead
      rem = submul!(rem, lc_rem, v^deg_rem, temp)
    end

    rem = mul!(rem, lc_q)
    actual_muls += 1

    rem = submul!(rem, term, q_tail, temp)

    if with_quo
      quo = addmul!(term, quo, lc_q, temp) # quo * lc_q + term; must be last since it overwrites term
    end
    deg_rem = degree(rem, i, jet) # -1 if rem is zero
  end

  if actual_muls < delta && (with_quo || !is_zero(rem))
    pad_factor = lc_q^(delta - actual_muls)
    if with_quo
      quo = mul!(quo, pad_factor)
    end
    if !is_zero(rem)
      rem = mul!(rem, pad_factor)
    end
  end

  return (quo, rem)
end

resultant(r1::PolyT, r2::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = resultant(r1, r2, __checked_vtj(r1, var))

@doc raw"""
    resultant(f::PolyT, g::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem} -> PolyT

Return the resultant of `f` and `g` regarded as univariate polynomials in the jet variable specified by `i` and
`jet`.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.
"""
function resultant(r1::PolyT, r2::PolyT, i::Int, jet::Vector{Int}) where {PolyT <: ActionPolyRingElem}
  check_parent(r1, r2)
  S = parent(r1)
  @req __is_valid_jet(S, i, jet) "Invalid jet variable"
  jtu = __jtu_idx(S)
  if haskey(jtu, (i, jet))
    return S(resultant(__inner_poly(r1), __inner_poly(r2), jtu[(i, jet)]))
  end
  if is_zero(r1) || is_zero(r2)
    return zero(S)
  end
  return one(S)
end

resultant(r1::PolyT, r2::PolyT, jet_idx::Tuple{Int, Vector{Int}}) where {PolyT <: ActionPolyRingElem} = resultant(r1, r2, jet_idx...)
resultant(r1::PolyT, r2::PolyT, i::Int) where {PolyT <: ActionPolyRingElem} = resultant(r1, r2, gen(parent(r1), i))

@doc raw"""
    discriminant(p::ActionPolyRingElem)

Return the discriminant of `p`.
"""
function discriminant(p::ActionPolyRingElem)
  if is_constant(p)
    is_zero(p) && return zero(p)
    return one(p)
  end

  ld = leader(p)
  dp = derivative(p, ld)
  is_zero(dp) && return zero(p)

  n = degree(p, ld)
  res = resultant(p, dp, ld)
  if n % 4 in (2, 3)
    res = -res
  end

  # In positive characteristic the degree of the derivative may be less than n - 1
  k = n - 2 - degree(dp, ld)
  return k < 0 ? divexact(res, initial(p)) : res * initial(p)^k
end

###############################################################################
#
#  Univariate functionality
#
###############################################################################

@doc raw"""
    is_univariate(p::ActionPolyRingElem)

Return `true` if `p` is a polynomial in a single jet variable and `false` otherwise.
"""
is_univariate(apre::ActionPolyRingElem) = is_univariate(data(apre))

function is_univariate_with_data(apre::ActionPolyRingElem)
  flag, gen_idx = is_univariate_with_data(data(apre))
  is_zero(gen_idx) && return flag, gen_idx
  return flag, findfirst(==(gen_idx), __perm_for_sort(parent(apre)))
end

is_univariate(apr::ActionPolyRing) = false

@doc raw"""
    to_univariate(R::PolyRing{T}, p::ActionPolyRingElem{T}) where {T <: RingElement}

Assuming the polynomial `p` is actually a univariate polynomial, convert the polynomial to a univariate polynomial in the
given univariate polynomial ring `R`. An exception is raised if the polynomial `p` involves more than one jet variable.
"""
to_univariate(R::PolyRing{T}, apre::ActionPolyRingElem{T}) where {T <: RingElement} = to_univariate(R, data(apre))

@doc raw"""
    to_univariate(p::ActionPolyRingElem)

Assuming the polynomial `p` is actually a univariate polynomial in the jet variable `x`, convert the polynomial to a univariate
polynomial in a univariate polynomial ring over the same coefficient ring in the variable `x`. If `p` is constant, it is considered
to be a polynomial in the largest tracked jet variable of its parent. An exception is raised if the polynomial `p` involves
more than one jet variable.
"""
function to_univariate(apre::ActionPolyRingElem)
  flag, var = is_univariate_with_data(apre)
  flag || error("Polynomial is not univariate.")
  if is_zero(var)
    var = 1
  end
  apr = parent(apre)
  x = symbols(apr)[var]
  R, _ = coefficient_ring(apr)[x]
  return to_univariate(R, apre)
end

#----

univariate_coefficients(r::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = univariate_coefficients(r, __checked_vtj(r, var))

@doc raw"""
    univariate_coefficients(p::ActionPolyRingElem, i::Int, jet::Vector{Int})

Return the coefficient vector of `p` regarded as a univariate polynomial in the jet variable specified by `i` and
`jet`, leading with the constant coefficient.

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.
"""
function univariate_coefficients(r::ActionPolyRingElem, i::Int, jet::Vector{Int})
  apr = parent(r)
  d = degree(r, i, jet)
  d == -1 && return elem_type(apr)[]
  d == 0 && return [deepcopy(r)]

  # Extracting the coefficients from the inner polynomial avoids sorting the terms by the ranking
  p = __inner_poly(r)
  v = __jtu_idx(apr)[(i, jet)]
  return [apr(__univariate_coeff(p, v, k)) for k in 0:d]
end

univariate_coefficients(r::ActionPolyRingElem, jet_idx::Tuple{Int, Vector{Int}}) = univariate_coefficients(r, jet_idx...)
univariate_coefficients(r::ActionPolyRingElem, i::Int) = univariate_coefficients(r, gen(parent(r), i))

#----

univariate_leading_coefficient(r::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = univariate_leading_coefficient(r, __checked_vtj(r, var))

@doc raw"""
    univariate_leading_coefficient(p::ActionPolyRingElem, i::Int, jet::Vector{Int})

Return the leading coefficient of `p` regarded as a univariate polynomial in the jet variable specified by `i` and
`jet`. Note that in case where the jet variable coincides with the leader of `p`, this result is just the initial of `p`;
see [`initial`](@ref initial).

This method allows all versions described in [Specifying jet variables](@ref specifying_jet_variables); see the online documentation.
"""
function univariate_leading_coefficient(r::ActionPolyRingElem, i::Int, jet::Vector{Int})
  d = degree(r, i, jet)
  @req d > -1 "The zero polynomial has no leading coefficient"
  d == 0 && return deepcopy(r)

  apr = parent(r)
  return apr(__univariate_coeff(__inner_poly(r), __jtu_idx(apr)[(i, jet)], d))
end

univariate_leading_coefficient(r::ActionPolyRingElem, jet_idx::Tuple{Int, Vector{Int}}) = univariate_leading_coefficient(r, jet_idx...)
univariate_leading_coefficient(r::ActionPolyRingElem, i::Int) = univariate_leading_coefficient(r, gen(parent(r), i))

###############################################################################
#
#  Evaluation
#
###############################################################################

# We let UnivPoly handle the calculations, so we need to permute argument vectors
function __permute_vals(S::ActionPolyRing, A::Vector)
  perm = invperm(__perm_for_sort(S))
  n = nvars(S)
  m = length(A)
  @req m <= n "Too many values"
  z = is_empty(A) ? zero(coefficient_ring(S)) : zero(parent(A[1]))
  return [k <= m ? A[k] : z for k in perm]
end

# Full substitutions with zero padding
@doc raw"""
    evaluate(a::ActionPolyRingElem{T}, vals::Vector{V}) where {T <: RingElement, V <: RingElement}

Evaluate the polynomial expression by substituting in the supplied values in the array `vals` for each of the
tracked jet variables. The evaluation will succeed if multiplication is defined between elements of the
coefficient ring of `a` and elements of `vals`.
"""
evaluate(a::ActionPolyRingElem{T}, vals::Vector{V}) where {T <: RingElement, V <: RingElement} = evaluate(data(a), __permute_vals(parent(a), vals))

(a::ActionPolyRingElem{T})() where {T <: RingElement} = evaluate(a, T[])
(a::ActionPolyRingElem{T})(vals::T...) where {T <: RingElement} = evaluate(a, collect(vals))
(a::ActionPolyRingElem{T})(val::V, vals::V...) where {T <: RingElement, V <: Union{Integer, Rational, AbstractFloat}} = evaluate(a, [val, vals...])
(a::ActionPolyRingElem{T})(vals::Union{NCRingElem, RingElement}...) where {T <: RingElement} = evaluate(a, collect(vals))

# Partial substitutions
@doc raw"""
    evaluate(a::ActionPolyRingElem{T}, vars::Vector{Int}, vals::Vector{V}) where {T <: RingElement, V <: RingElement}

Evaluate the polynomial expression by substituting in the supplied values in the array `vals` for
the corresponding jet variables specified by the indices given by the array `vars`; see
[Specifying jet variables](@ref specifying_jet_variables). The values must be coercible into the parent of `a`,
which also contains the result.
"""
evaluate(a::ActionPolyRingElem{T}, vars::Vector{Int}, vals::Vector{V}) where {T <: RingElement, V <: RingElement} = __evaluate(a, __perm_for_sort(parent(a))[vars], vals)

@doc raw"""
    evaluate(a::PolyT, vars::Vector{PolyT}, vals::Vector{V}) where {PolyT <: ActionPolyRingElem, V <: RingElement}

Evaluate the polynomial expression by substituting in the supplied values in the array `vals` for
the corresponding jet variables from the vector `vars`; see
[Specifying jet variables](@ref specifying_jet_variables). The values must be coercible into the parent of `a`,
which also contains the result.
"""
evaluate(a::PolyT, vars::Vector{PolyT}, vals::Vector{V}) where {PolyT <: ActionPolyRingElem, V <: RingElement} = __evaluate(a, Int[__checked_upoly_idx(a, x) for x in vars], vals)

# Substitute `vals` for the jet variables at the positions `upoly_idxs` in `base_ring(parent(a))`
function __evaluate(a::ActionPolyRingElem, upoly_idxs::Vector{Int}, vals::Vector{<:RingElement})
  S = parent(a)
  p = evaluate(data(a), upoly_idxs, elem_type(base_ring(S))[data(S(v)) for v in vals])
  # If nothing is substituted, `p` shares its inner polynomial with `a`
  return S(data(p) === data(data(a)) ? deepcopy(p) : p)
end

###############################################################################
#
#  Iterators
#
###############################################################################

@doc raw"""
    coefficients(p::ActionPolyRingElem)

Return an iterator for the coefficients of `p` with respect to the ranking of the parent of `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = difference_polynomial_ring(ZZ, [:a, :b, :c], 4; partition = [[0,1,1],[1,0,0]]); f = -2*a*b + a*c + 3*b^2;

julia> cf = coefficients(f)
Coefficients iterator of 3*b[0,0,0,0]^2 - 2*a[0,0,0,0]*b[0,0,0,0] + c[0,0,0,0]*a[0,0,0,0]

julia> collect(cf)
3-element Vector{ZZRingElem}:
  3
 -2
  1
```
"""
coefficients(a::ActionPolyRingElem{T}) where {T} = ActionPolyCoeffs{typeof(a)}(a)

@doc raw"""
    exponents(p::ActionPolyRingElem)

Return an iterator for the exponents of `p` with respect to the ranking of the parent of `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = difference_polynomial_ring(ZZ, [:a, :b, :c], 4; partition = [[0,1,1],[1,0,0]]); f = -2*a*b + a*c + 3*b^2;

julia> ef = exponents(f)
Exponents iterator of 3*b[0,0,0,0]^2 - 2*a[0,0,0,0]*b[0,0,0,0] + c[0,0,0,0]*a[0,0,0,0]

julia> collect(ef)
3-element Vector{Vector{Int64}}:
 [2, 0, 0]
 [1, 0, 1]
 [0, 1, 1]
```
"""
exponents(a::ActionPolyRingElem{T}) where {T} = ActionPolyExponentVectors{typeof(a)}(a)

@doc raw"""
    monomials(p::ActionPolyRingElem)

Return an iterator for the monomials of `p` with respect to the ranking of the parent of `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = difference_polynomial_ring(ZZ, [:a, :b, :c], 4; partition = [[0,1,1],[1,0,0]]); f = -2*a*b + a*c + 3*b^2;

julia> mf = monomials(f)
Monomials iterator of 3*b[0,0,0,0]^2 - 2*a[0,0,0,0]*b[0,0,0,0] + c[0,0,0,0]*a[0,0,0,0]

julia> collect(mf)
3-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 b[0,0,0,0]^2
 a[0,0,0,0]*b[0,0,0,0]
 a[0,0,0,0]*c[0,0,0,0]
```
"""
monomials(a::ActionPolyRingElem{T}) where {T} = ActionPolyMonomials{typeof(a)}(a)

@doc raw"""
    terms(p::ActionPolyRingElem)

Return an iterator for the terms of `p` with respect to the ranking of the parent of `p`.

# Examples

```jldoctest
julia> dpr, (a,b,c) = difference_polynomial_ring(ZZ, [:a, :b, :c], 4; partition = [[0,1,1],[1,0,0]]); f = -2*a*b + a*c + 3*b^2;

julia> tf = terms(f)
Terms iterator of 3*b[0,0,0,0]^2 - 2*a[0,0,0,0]*b[0,0,0,0] + c[0,0,0,0]*a[0,0,0,0]

julia> collect(tf)
3-element Vector{DifferencePolyRingElem{ZZRingElem}}:
 3*b[0,0,0,0]^2
 -2*a[0,0,0,0]*b[0,0,0,0]
 a[0,0,0,0]*c[0,0,0,0]
```
"""
terms(a::ActionPolyRingElem{T}) where {T} = ActionPolyTerms{typeof(a)}(a)

__iter_helper(f, poly, state) = state < length(poly) ? (f(poly, state + 1), state + 1) : nothing

Base.iterate(x::ActionPolyCoeffs, state = 0) = __iter_helper(coeff, x.poly, state)
Base.iterate(x::ActionPolyExponentVectors, state = 0) = __iter_helper(exponent_vector, x.poly, state)
Base.iterate(x::ActionPolyMonomials, state = 0) = __iter_helper(monomial, x.poly, state)
Base.iterate(x::ActionPolyTerms, state = 0) = __iter_helper(term, x.poly, state)

Base.length(x::Union{ActionPolyCoeffs, ActionPolyExponentVectors, ActionPolyMonomials, ActionPolyTerms}) = length(x.poly)

Base.eltype(::Type{ActionPolyCoeffs{PolyT}}) where {PolyT<:ActionPolyRingElem} = elem_type(coefficient_ring_type(PolyT))
Base.eltype(::Type{ActionPolyExponentVectors{PolyT}}) where {PolyT<:ActionPolyRingElem} = Vector{Int}
Base.eltype(::Type{ActionPolyMonomials{PolyT}}) where {PolyT<:ActionPolyRingElem} = PolyT
Base.eltype(::Type{ActionPolyTerms{PolyT}}) where {PolyT<:ActionPolyRingElem} = PolyT

###############################################################################
#
#  Promotion rules
#
###############################################################################

function AbstractAlgebra.promote_rule(::Type{PolyT}, ::Type{V}) where
        {T<:RingElement, V<:RingElement, PolyT<:ActionPolyRingElem{T}}
    AbstractAlgebra.promote_rule(T, V) == T ? PolyT : Union{}
end

AbstractAlgebra.promote_rule(::Type{PolyT}, ::Type{PolyT}) where
        {T<:RingElement, PolyT<:ActionPolyRingElem{T}} = PolyT

###############################################################################
#
#  Random generation
#
###############################################################################

rand(rng::AbstractRNG, apr::ActionPolyRing, term_range::AbstractUnitRange{Int},
     exp_bound::AbstractUnitRange{Int}, v...) = apr(rand(rng, base_ring(apr), term_range, exp_bound, v...))

rand(apr::ActionPolyRing, term_range, exp_bound, v...) = rand(Random.default_rng(), apr, term_range, exp_bound, v...)

###############################################################################
#
#  Conformance test element generation
#
###############################################################################

ConformanceTests.generate_element(R::ActionPolyRing{ZZRingElem}) = rand(R, 0:4, 0:10, -10:10)
ConformanceTests.generate_element(R::ActionPolyRing{ZZModRingElem}) = rand(R, 0:4, 0:10, -10:10)
ConformanceTests.generate_element(R::ActionPolyRing{QQPolyRingElem}) = rand(R, 0:4, 0:5, 0:2, -10:10)
ConformanceTests.generate_element(R::ActionPolyRing{QQMPolyRingElem}) = rand(R, 0:4, 0:5, 0:2, 0:2, -10:10)

###############################################################################
#
#  Misc
#
###############################################################################

symbols(apr::ActionPolyRing) = symbols(base_ring(apr))[__perm_for_sort(apr)]

canonical_unit(apre::ActionPolyRingElem) = canonical_unit(data(apre))

###############################################################################
#
#  Aux action polynomial rings
#
###############################################################################

# =========================================
# Getters for ring elements and rings
# =========================================

# Element getters
data(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem}) = dpre.p

__is_perm_up_to_date(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem}) = dpre.perm_epoch == __ranking_epoch(parent(dpre))

# Ring getters
base_ring(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.upoly_ring
__jtu_idx(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.jet_to_upoly_idx
# The jet vectors stored here are shared with the keys of `__jtu_idx(dpr)` and must not be mutated; copy them before modifying.
__utj(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.upoly_idx_to_jet
__are_perms_up_to_date(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.are_perms_up_to_date
__ranking_epoch(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.ranking_epoch

# =========================================
# Permutation getters
# =========================================

function __perm_for_sort(dpr::Union{DifferencePolyRing, DifferentialPolyRing})
  if !__are_perms_up_to_date(dpr)
    __set_perm_for_sort!(dpr)
  end
  return dpr.permutation
end

function __perm_for_sort_poly(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem})
  # Adding jet variables does not change the term order of existing elements, only changing the ranking does
  if !__is_perm_up_to_date(dpre)
    __set_perm_for_sort_poly!(dpre)
  end
  return dpre.permutation
end

# =========================================
# Setters for internal state (begin)
# =========================================

function __set_are_perms_up_to_date!(dpr::Union{DifferencePolyRing, DifferentialPolyRing}, update::Bool)
  dpr.are_perms_up_to_date = update
  return dpr
end

function __increment_ranking_epoch!(dpr::Union{DifferencePolyRing, DifferentialPolyRing})
  dpr.ranking_epoch += 1
  return dpr
end

function __set_is_perm_up_to_date!(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem}, update::Bool)
  dpre.perm_epoch = update ? __ranking_epoch(parent(dpre)) : 0
  return dpre
end

# Set the ranking of `dpr` to `ran`. Term orders computed for the previous ranking become outdated.
function __set_ranking!(dpr::Union{DifferencePolyRing, DifferentialPolyRing}, ran::ActionPolyRingRanking)
  dpr.ranking = ran
  __set_are_perms_up_to_date!(dpr, false)
  __increment_ranking_epoch!(dpr)
  return dpr
end

# Set the underlying polynomial of `dpre` to `p`. The term order of `dpre` becomes outdated.
function __set_data!(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem}, p::AbstractAlgebra.UniversalPolyRingElem)
  dpre.p = p
  __set_is_perm_up_to_date!(dpre, false)
  return dpre
end

function __set_perm_for_sort!(dpr::Union{DifferencePolyRing, DifferentialPolyRing})
  dpr.permutation = __sortperm_jets(dpr, __utj(dpr))
  __set_are_perms_up_to_date!(dpr, true)
  return dpr
end

function __set_perm_for_sort_poly!(dpre::Union{DifferencePolyRingElem, DifferentialPolyRingElem})
  # No upgrade: only the occurring jet variables are needed
  p = data(data(dpre))
  dpre.permutation = length(p) <= 1 ? collect(1:length(p)) : sortperm(eachcol(__ranked_exponents(dpre, p)); rev = true)
  __set_is_perm_up_to_date!(dpre, true)
  return dpre
end

# Return the exponent vectors of the terms of the inner polynomial `p` of `apre` as columns, restricted to the occurring jet variables
# in ranking order.
function __ranked_exponents(apre::ActionPolyRingElem, p::MPolyRingElem)
  # Single exponents cost a library call each, so read whole exponent vectors once
  exps = [exponent_vector(p, t) for t in 1:length(p)]
  is_occurring = zeros(Int, nvars(parent(p)))
  foreach(e -> is_occurring .|= e, exps)
  return [e[k] for k in __sorted_var_upoly_idxs(apre, findall(!is_zero, is_occurring)), e in exps]
end

# Read single exponents directly to avoid exponent vectors of all tracked jet variables
__ranked_exponents(apre::ActionPolyRingElem, p::AbstractAlgebra.Generic.MPoly) = [exponent(p, t, k) for k in __sorted_var_upoly_idxs(apre), t in 1:length(p)]

# Return the permutation that sorts `jets` decreasingly with respect to the ranking of `apr`.
function __sortperm_jets(apr::ActionPolyRing, jets::Vector{Tuple{Int, Vector{Int}}})
  M = riquier_matrix(ranking(apr))
  # All values compared in __is_less_jet are bounded by maximum(abs, M) * (1 + maximal jet order),
  # so Int arithmetic is safe if this bound fits into an Int
  max_ord = maximum(jet_idx -> sum(jet_idx[2]), jets; init = 0)
  M_sort = maximum(abs, M) * (1 + max_ord) <= typemax(Int) ? Matrix{Int}(M) : M
  m = n_action_indeterminates(apr)
  return sortperm(jets; rev = true, lt = (a, b) -> __is_less_jet(M_sort, m, a, b))
end

# Return `true` if the jet variable with index `jet_idx1` is smaller than the one with index `jet_idx2` with respect
# to the Riquier matrix `M`, whose first `m` columns correspond to the action indeterminates.
function __is_less_jet(M::Union{ZZMatrix, Matrix{Int}}, m::Int, jet_idx1::Tuple{Int, Vector{Int}}, jet_idx2::Tuple{Int, Vector{Int}})
  i1, J1 = jet_idx1
  i2, J2 = jet_idx2
  for k in 1:size(M, 1)
    val1 = M[k, i1]
    for l in 1:length(J1)
      val1 += M[k, m + l] * J1[l]
    end
    val2 = M[k, i2]
    for l in 1:length(J2)
      val2 += M[k, m + l] * J2[l]
    end
    val1 != val2 && return val1 < val2
  end
  return false
end

# =========================================
# Setters for internal state (end)
# =========================================

# Return the tracked jet variable of `apr` specified by `jet_idx`. Assumes that it is tracked.
__jtv(apr::ActionPolyRing, jet_idx::Tuple{Int, Vector{Int}}) = apr(gen(base_ring(apr), __jtu_idx(apr)[jet_idx]))

# Return the position of the jet variable `var` in the generators of `base_ring(parent(var))`.
# Reading the exponent vector is much cheaper than `var_index`, which is linear in the number of generators.
__upoly_idx(var::ActionPolyRingElem) = findfirst(!is_zero, exponent_vector(data(var), 1))

# Sort the positions `upoly_idxs` in `base_ring(parent(apre))` of the jet variables occurring in `apre` by the ranking, largest first
# (pass them if already known). If the ring permutation is outdated, only these are sorted instead of all tracked jet variables.
function __sorted_var_upoly_idxs(apre::ActionPolyRingElem, upoly_idxs::Vector{Int} = var_indices(data(apre)))
  apr = parent(apre)
  __are_perms_up_to_date(apr) || return upoly_idxs[__sortperm_jets(apr, __utj(apr)[upoly_idxs])]
  is_occurring = falses(ngens(base_ring(apr)))
  is_occurring[upoly_idxs] .= true
  return filter(k -> is_occurring[k], __perm_for_sort(apr))
end

# Return the index `(i, jet)` of the jet variable `var`.
# The returned jet vector is shared with the internal index maps and must not be mutated; copy it before modifying.
__vtj(var::ActionPolyRingElem) = __utj(parent(var))[__upoly_idx(var)]

# Return the inner polynomial of `apre`, upgraded to the current inner polynomial ring of the parent.
function __inner_poly(apre::ActionPolyRingElem)
  AbstractAlgebra.upgrade!(data(apre))
  return data(data(apre))
end

# AA's generic `coeff(p, vars, exps)` returns polynomials holding the stored coefficients of `p` itself
__univariate_coeff(p::MPolyRingElem, v::Int, k::Int) = coeff(p, [v], [k])
__univariate_coeff(p::AbstractAlgebra.Generic.MPoly, v::Int, k::Int) = deepcopy(coeff(p, [v], [k]))

# Return the position of `var` in `base_ring(parent(p))` after checking that `var` is a jet variable of the parent of `p`.
function __checked_upoly_idx(p::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem}
  check_parent(p, var)
  @req is_gen(var) "Not a jet variable"
  return __upoly_idx(var)
end

# Return the index `(i, jet)` of `var` after checking that `var` is a jet variable of the parent of `p`.
__checked_vtj(p::PolyT, var::PolyT) where {PolyT <: ActionPolyRingElem} = __utj(parent(p))[__checked_upoly_idx(p, var)]

# Check if `(i, jet)` specifies a jet variable of `apr`, tracked or not.
__is_valid_jet(apr::ActionPolyRing, i::Int, jet::Vector{Int}) = i in 1:n_action_indeterminates(apr) && length(jet) == n_action_maps(apr) && all(>=(0), jet)

function __add_new_jetvar!(apr::ActionPolyRing, jet_idxs::Vector{Tuple{Int, Vector{Int}}})
  @req ngens(base_ring(apr)) == length(__utj(apr)) "The inner polynomial ring was extended outside of the action polynomial ring"
  __set_are_perms_up_to_date!(apr, false)
  s_vec = map(jet_idx -> string(action_indeterminates(apr)[jet_idx[1]]) * "[" * join(jet_idx[2], ",") * "]", jet_idxs)::Vector{String}
  new_vars = apr.(gens(base_ring(apr), s_vec))
  utj = __utj(apr)
  for (i, jet) in jet_idxs
    jet_idx = (i, copy(jet)) # the jet is stored, so it must not be shared with the caller
    push!(utj, jet_idx) # new jet variables are appended to upoly_ring, so the position is the new length of utj
    __jtu_idx(apr)[jet_idx] = length(utj)
  end
  return new_vars
end

__add_new_jetvar!(apr::ActionPolyRing, i::Int, jet::Vector{Int}) = __add_new_jetvar!(apr, [(i, jet)])

# Track the jet variables whose jets arise from those of the jet variables of `apre` by adding `d`. Return a dictionary
# mapping the position in `base_ring(parent(apre))` of each jet variable of `apre` to the position of its shifted jet variable.
function __add_shifted_jetvars!(apre::ActionPolyRingElem, d::Vector{Int})
  apr = parent(apre)
  upoly_idxs = var_indices(data(apre))
  shifted_jet_idxs = [(i, jet + d) for (i, jet) in __utj(apr)[upoly_idxs]]
  jtu = __jtu_idx(apr)
  new_jet_idxs = filter(jet_idx -> !haskey(jtu, jet_idx), shifted_jet_idxs)
  if !is_empty(new_jet_idxs)
    __add_new_jetvar!(apr, new_jet_idxs)
  end
  return Dict{Int, Int}(k => jtu[jet_idx] for (k, jet_idx) in zip(upoly_idxs, shifted_jet_idxs))
end

###############################################################################
#
#  Construction / Getter
#
###############################################################################

@doc raw"""
    ranking(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) -> ActionPolyRingRanking

Return the ranking of the jet variables of the difference or differential polynomial ring `dpr`.
"""
ranking(dpr::Union{DifferencePolyRing, DifferentialPolyRing}) = dpr.ranking

@doc raw"""
    set_ranking!(A::ActionPolyRing;
                 partition_name::Symbol = :default,
                 index_ordering_name::Symbol = :default,
                 partition::Vector{Vector{Int}} = Vector{Int}[],
                 index_ordering_matrix::ZZMatrix = zero_matrix(ZZ, 0, 0))

This method configures the ranking of the action polynomial ring `A`, using an ordered partition of the action indeterminates and a monomial ordering on the indices. The ranking can be specified either by choosing predefined naming options or by explicitly providing a custom configuration.

# Keyword Arguments
- `partition_name`: Determines the partition of the action indeterminates of `A`. Supported values are:
  - `:top`: groups all action indeterminates into a single block,
  - `:pot`: separates each action indeterminate into its own block,
  - `:default`: uses `:top` unless a custom partition is specified.

- `index_ordering_name`: Specifies the ordering on the multiindices. Supported values are:
  - `:lex`: lexicographic ordering,
  - `:deglex`: degree lexicographic ordering,
  - `:invlex`: inverse lexicographic ordering,
  - `:deginvlex`: degree inverse lexicographic ordering,
  - `:degrevlex`: degree reverse lexicographic ordering,
  - `:default`: uses `:lex` unless a custom matrix is specified.

- `partition`: A custom partition of the action indeterminates, represented as a vector of characteristic vectors. The action indeterminates corresponding to the first characteristic vectors are considered largest and so on.

- `index_ordering_matrix`: A custom matrix representing a monomial ordering on the indices. Its number of columns must equal `n_action_maps(A)`,
  and the induced ordering must be total and global, i.e. the matrix has full column rank and the first nonzero entry of each column is positive.

If both a name and a custom value are provided, they must define the same partition or ordering, respectively.

# Examples

```jldoctest
julia> dpr = differential_polynomial_ring(ZZ, [:a, :b, :c], 4; partition_name = :pot, index_ordering_name = :degrevlex)[1]; ranking(dpr)
Ranking of differential polynomial ring in 3 action indeterminates over ZZ
with action indeterminates partitioned by
  [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
and ordering of the indices defined by
  [1    1    1    1]
  [0    0    0   -1]
  [0    0   -1    0]
  [0   -1    0    0]

julia> set_ranking!(dpr; partition = [[0,1,1],[1,0,0]], index_ordering_matrix = identity_matrix(ZZ, 4))
Ranking of differential polynomial ring in 3 action indeterminates over ZZ
with action indeterminates partitioned by
  [[0, 1, 1], [1, 0, 0]]
and ordering of the indices defined by
  [1   0   0   0]
  [0   1   0   0]
  [0   0   1   0]
  [0   0   0   1]

julia> set_ranking!(dpr)
Ranking of differential polynomial ring in 3 action indeterminates over ZZ
with action indeterminates partitioned by
  [[1, 1, 1]]
and ordering of the indices defined by
  [1   0   0   0]
  [0   1   0   0]
  [0   0   1   0]
  [0   0   0   1]
```
"""
function set_ranking!(dpr::PolyT;
    partition_name::Symbol = :default,
    index_ordering_name::Symbol = :default,
    partition::Vector{Vector{Int}} = Vector{Int}[],
    index_ordering_matrix::ZZMatrix = zero_matrix(ZZ, 0, 0)
  ) where {PolyT <: ActionPolyRing}

  m, n = n_action_indeterminates(dpr), n_action_maps(dpr)
  ran = ActionPolyRingRanking{PolyT}(dpr, __compute_ranking_params(m, n, partition_name, index_ordering_name, partition, index_ordering_matrix)...)
  __set_ranking!(dpr, ran)
  return ran
end

# The partition of `m` action indeterminates with the name `:top` (one part) or `:pot` (one part per action indeterminate)
__named_partition(name::Symbol, m::Int) = name == :pot ? [[Int(i == j) for j in 1:m] for i in 1:m] : [fill(1, m)]

function __compute_ranking_params(m::Int, n::Int, partition_name::Symbol, index_ordering_name::Symbol,
                                  partition::Vector{Vector{Int}}, index_ordering_matrix::ZZMatrix)
  @req partition_name in (:top, :pot, :default) "Invalid name of partition"
  if is_empty(partition)
    partition = __named_partition(partition_name, m) # :top by default
  else
    @req __is_valid_partition(partition, m) "Not a partition of the number of action indeterminates"
    @req partition_name == :default || partition == __named_partition(partition_name, m) "The partition provided does not match its name"
    partition = deepcopy(partition)
  end

  R, _ = polynomial_ring(QQ, n; cached = false) # We use a dummy polynomial ring to extract canonical matrices of monomial orderings
  named_ordering = monomial_ordering(R, index_ordering_name == :default ? :lex : index_ordering_name)
  if is_empty(index_ordering_matrix)
    index_ordering_matrix = canonical_matrix(named_ordering)
  else
    @req ncols(index_ordering_matrix) == n "The number of columns of the matrix provided must equal $n"
    index_ordering_matrix = deepcopy(index_ordering_matrix)
  end
  @req rank(index_ordering_matrix) == n "The ordering of the multiindices is not total"
  ordering = matrix_ordering(R, index_ordering_matrix)
  @req is_global(ordering) "The ordering of the multiindices is not global"
  @req index_ordering_name == :default || canonical_matrix(ordering) == canonical_matrix(named_ordering) "The matrix provided does not match its name"
  return (partition, index_ordering_matrix)
end

###############################################################################
#
#  Field access and related stuff (rankings)
#
###############################################################################


@doc raw"""
    parent(r::ActionPolyRingRanking)

Return the action polynomial ring `A` with `r = ranking(A)`.
"""
parent(ran::ActionPolyRingRanking) = ran.ring

@doc raw"""
    partition(r::ActionPolyRingRanking) -> Vector{Vector{Int}}

Return the partition of the action indeterminates defined by the ranking `r`
of the action polynomial ring `A`, where `r = ranking(A)`.
"""
partition(ran::ActionPolyRingRanking) = ran.partition

@doc raw"""
    index_ordering_matrix(r::ActionPolyRingRanking) -> ZZMatrix

Return the matrix inducing the monomial ordering of the multiindices defined
by the ranking `r` of the action polynomial ring `A`, where `r = ranking(A)`.
"""
index_ordering_matrix(ran::ActionPolyRingRanking) = ran.index_ordering_matrix

@doc raw"""
    riquier_matrix(r::ActionPolyRingRanking) -> ZZMatrix

Return a Riquier matrix that induces the ranking `r` of the action polynomial ring `A`, where `r = ranking(A)`.
"""
function riquier_matrix(ran::ActionPolyRingRanking)
  if !isdefined(ran, :riquier_matrix)
    par = partition(ran)
    apr = parent(ran)
    upper_part = block_diagonal_matrix([matrix(ZZ, length(par)-1, n_action_indeterminates(apr), vcat(par[1:end-1]...)), index_ordering_matrix(ran)])
    lower_part = block_diagonal_matrix([__in_block_tie_breaking_matrix(par), zero_matrix(ZZ, 0, n_action_maps(apr))])
    ran.riquier_matrix = vcat(upper_part, lower_part)
  end
  return ran.riquier_matrix
end

###############################################################################
#
#  Aux rankings
#
###############################################################################

__is_valid_partition(par::Vector{Vector{Int}}, m::Int) = all(par_elt -> length(par_elt) == m, par) && all(!is_zero, par) && sum(par) == fill(1, m) && all(par_elt -> all(j -> par_elt[j] == 0 || par_elt[j] == 1, 1:m), par)

function __in_block_tie_breaking_matrix(partition::Vector{Vector{Int}})
  m = length(partition[1])
  max_ones = maximum(count(is_one, vec) for vec in partition)
  result = zero_matrix(ZZ, max_ones - 1, m)
  for vec in partition
    pos = 1
    ones_seen = 0
    total_ones = count(is_one, vec)
    for j in 1:m
      if is_one(vec[j])
        ones_seen += 1
        if ones_seen == total_ones
          break
        end
        result[pos, j] = ZZ(1)
        pos += 1
      end
    end
  end
  return result
end

