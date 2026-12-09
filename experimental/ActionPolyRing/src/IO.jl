###############################################################################
#
#  Action Maps
#
###############################################################################

__show_name(::TrivialActionDerivation) = "Zero derivation"
__show_name(::NontrivialActionDerivation) = "Derivation"
__show_name(::TrivialActionShift) = "Identity shift"
__show_name(::NontrivialActionShift) = "Shift operator"

function Base.show(io::IO, ::MIME"text/plain", m::Union{TrivialActionDerivation, TrivialActionShift})
  io = pretty(io)
  print(io, __show_name(m), " on ", Lowercase(), domain(m))
end

function Base.show(io::IO, ::MIME"text/plain", m::Union{NontrivialActionDerivation, NontrivialActionShift})
  io = pretty(io)
  R = domain(m)
  print(io, __show_name(m), " on ", Lowercase(), R)

  if applicable(gens, R)
    print(io, "\ndefined by")
    print(io, Indent())
    for g in gens(R)
      print(io, "\n", g, " -> ", m(g))
    end
    print(io, Dedent())
  else
    print(io, "\ninduced by\n")
    print(io, Indent())
    show(io, MIME"text/plain"(), __underlying_map(m))
    print(io, Dedent())
  end
end

function Base.show(io::IO, m::ActionMap)
  io = pretty(io)
  if is_terse(io)
    print(io, __show_name(m))
  else
    print(io, __show_name(m), " on ")
    print(terse(io), Lowercase(), domain(m))
  end
end

###############################################################################
#
#  Action polynomial rings
#
###############################################################################

__show_name(::DifferencePolyRing) = "Difference polynomial ring"
__show_name(::DifferentialPolyRing) = "Differential polynomial ring"
__action_maps_show_name(::DifferencePolyRing) = "endomorphism"
__action_maps_show_name(::DifferentialPolyRing) = "derivation"

function Base.show(io::IO, ::MIME"text/plain", apr::ActionPolyRing)
  io = pretty(io)
  n = n_action_indeterminates(apr)
  print(io, __show_name(apr), " in ", ItemQuantity(n, "action indeterminate"), " ")
  join(io, action_indeterminates(apr), ", ")
  print(io, "\n")
  n_maps = n_action_maps(apr)
  print(io, "with ", ItemQuantity(n_maps, (n_maps == 1 ? "" : "commuting ") * __action_maps_show_name(apr)), "\n")
  print(io, Indent())
  print(io, "over ", Lowercase(), coefficient_ring(apr))
  print(io, Dedent())
end

function Base.show(io::IO, apr::ActionPolyRing)
  io = pretty(io)
  if is_terse(io)
    print(io, __show_name(apr))
  else
    print(io, __show_name(apr), " in ", ItemQuantity(n_action_indeterminates(apr), "action indeterminate"), " over ")
    print(terse(io), Lowercase(), coefficient_ring(apr))
  end
end

###############################################################################
#
#  Expressify
#
###############################################################################

@enable_all_show_via_expressify ActionPolyRingElem

function __expressify_coeff_monomial!(coeff_prod::Expr, x, e, ld_ind)
  @inbounds for i in (ld_ind + 1):length(e)
    if e[i] > 1
      push!(coeff_prod.args, Expr(:call, :^, x[i], e[i]))
    elseif e[i] == 1
      push!(coeff_prod.args, x[i])
    end
  end
end

function expressify(a::ActionPolyRingElem, x = symbols(parent(a)); context = nothing)
  es = exponents(a)
  length(es) == 0 && return Expr(:call, :+)

  # Find index and highest exponent of the leader of a
  ld_ind, cur_exp = (0, 0)
  for (i, v) in enumerate(first(es))
    if v != 0
      ld_ind, cur_exp = i, v
      break
    end
  end

  if ld_ind == 0 # a is an element of the base ring
    return Expr(:call, :+, expressify(coeff(a, 1), context = context))
  end

  sum = Expr(:call, :+)
  ld = x[ld_ind]
  prev_exp = cur_exp
  coeff_sum = Expr(:call, :+)
  for (c, e) in zip(coefficients(a), es)
    cur_exp = e[ld_ind]
    coeff_prod = Expr(:call, :*)
    push!(coeff_prod.args, expressify(c, context = context))
    __expressify_coeff_monomial!(coeff_prod, x, e, ld_ind)

    if cur_exp == prev_exp # still part of the coefficient sum
      push!(coeff_sum.args, coeff_prod)
      continue
    end

    # At this point, coeff_prod is part of the new coeff_sum, so we push the old (with the old exponent) and reset afterwards
    coeff_ld_exp_prod = Expr(:call, :*, coeff_sum) # Multiply coefficient term and exponent of the leader
    if prev_exp > 1
      push!(coeff_ld_exp_prod.args, Expr(:call, :^, ld, prev_exp))
    elseif prev_exp == 1
      push!(coeff_ld_exp_prod.args, ld)
    end
    push!(sum.args, coeff_ld_exp_prod)

    # Reset
    prev_exp = cur_exp
    coeff_sum = Expr(:call, :+, coeff_prod)
  end

  # At this point, the last summand is not yet pushed, so we do it manually
  coeff_ld_exp_prod = Expr(:call, :*, coeff_sum) # Multiply coefficient term and exponent of the leader
  if cur_exp > 1
    push!(coeff_ld_exp_prod.args, Expr(:call, :^, ld, cur_exp))
  elseif cur_exp == 1
    push!(coeff_ld_exp_prod.args, ld)
  end
  push!(sum.args, coeff_ld_exp_prod)

  return sum
end

###############################################################################
#
#  Iterators
#
###############################################################################

### Coefficients ###
function Base.show(io::IO, ci::ActionPolyCoeffs)
  io = pretty(io)
  if is_terse(io)
    print(io, "Coefficients iterator")
  else
    print(io, "Coefficients iterator of ")
    print(terse(io), ci.poly)
  end
end

### Exponents ###
function Base.show(io::IO, ei::ActionPolyExponentVectors)
  io = pretty(io)
  if is_terse(io)
    print(io, "Exponents iterator")
  else
    print(io, "Exponents iterator of ")
    print(terse(io), ei.poly)
  end
end

### Monomials ###
function Base.show(io::IO, mi::ActionPolyMonomials)
  io = pretty(io)
  if is_terse(io)
    print(io, "Monomials iterator")
  else
    print(io, "Monomials iterator of ")
    print(terse(io), mi.poly)
  end
end

### Terms ###
function Base.show(io::IO, ti::ActionPolyTerms)
  io = pretty(io)
  if is_terse(io)
    print(io, "Terms iterator")
  else
    print(io, "Terms iterator of ")
    print(terse(io), ti.poly)
  end
end

###############################################################################
#
#  Rankings
#
###############################################################################

function Base.show(io::IO, ::MIME"text/plain", ran::ActionPolyRingRanking)
  io = pretty(io)
  print(io, "Ranking of ", Lowercase(), parent(ran))
  print(io, "\n")
  print(io, "with action indeterminates partitioned by\n")
  print(io, Indent())
  print(io, partition(ran))
  print(io, Dedent())
  print(io, "\nand ordering of the indices defined by\n")
  print(io, Indent())
  show(io, MIME"text/plain"(), index_ordering_matrix(ran))
  print(io, Dedent())
end

function Base.show(io::IO, ran::ActionPolyRingRanking)
  io = pretty(io)
  if is_terse(io)
    print(io, "Ranking")
  else
    print(terse(io), "Ranking of ", Lowercase(), __show_name(parent(ran)))
  end
end

