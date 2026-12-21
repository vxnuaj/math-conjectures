import PlanarCover

/- A short audit for direct inspection, complementary to the complete inventory. -/
set_option format.width 140
set_option pp.fullNames true

#print Cover.Joined
#print Cover.SimpleConnected
#print Cover.Model
#print Cover.Voltage.bip
#print Cover.Voltage.Excludes
#print Cover.Voltage.distance
#print Cover.Voltage.ball
#print Cover.Voltage.unitCosts
#print Cover.Voltage.realE
#print Cover.Voltage.capacity
#print Cover.Voltage.resistance
#print Cover.RM.F
#print Cover.RM.marked
#print Cover.Voltage.Strip.Net
#print Cover.Voltage.Strip.Raised
#print Cover.Voltage.Strip.InFamily
#print Cover.RM.ratios
#print Cover.RM.M
#print Cover.Voltage.Bands.Specimen
#print Cover.Voltage.Family
#print Cover.Voltage.Closed
#print Cover.Voltage.separated
#print Cover.Voltage.comparable
#print Cover.Voltage.forbidden
#print Cover.Voltage.OneSum
#print Cover.Voltage.JoinClosed
#print Cover.Law.probability
#print Cover.Law.misses
#print Cover.Law.survival
#print Cover.Law.tailProb
#print Cover.Law.expected
#print Cover.price
#print Cover.Voltage.maxDeg
#print Cover.Voltage.actualWalk
#print Cover.Voltage.capWorst

#print Cover.vol
#print Cover.Law.H
#print Cover.Law.target
#print Cover.Law.estimate
#print Cover.Voltage.Thin
#print Cover.Voltage.Compared
#print Cover.Voltage.Rim
#print Cover.Voltage.Bands.label
#print Cover.Voltage.Bands.middle
#print Cover.Voltage.Bands.outer
#print Cover.Voltage.Bands.profile
#print Cover.Voltage.Five.Bridge
#print Cover.Voltage.Five.Side
#print Cover.Voltage.Five.localCosts
#print Cover.Voltage.Parallel.Limits
#print Cover.Voltage.Slabs.Access
#print Cover.Voltage.Slabs.Fixed
#print Cover.Voltage.Slabs.Price
#print Cover.Voltage.Slabs.Ranked
#print Cover.Voltage.Slabs.Solved
#print Cover.Voltage.Slabs.loss
#print Cover.Voltage.Strip.Controls
#print Cover.Voltage.Strip.Safe
#print Cover.Voltage.Strip.allowance
#print Cover.Voltage.Strip.mass
#print Cover.Voltage.Wired.Boundary
#print Cover.Voltage.Wired.LayerBudget
#print Cover.Voltage.Wired.Trial
#print Cover.Voltage.Wired.Harmonic
#print Cover.Voltage.Wired.normalized
#print Cover.Voltage.Wired.UnitFlow
#print Cover.Voltage.Wired.loss
#print Cover.RM.P

#check @Cover.RM.sharp
#print axioms Cover.RM.sharp

#check @Cover.RM.bounds
#print axioms Cover.RM.bounds

#check @Cover.RM.theta
#print axioms Cover.RM.theta

#check @Cover.RM.refined
#print axioms Cover.RM.refined

#check @Cover.RM.asymptotics
#print axioms Cover.RM.asymptotics

#check @Cover.Voltage.triangle_pair
#print axioms Cover.Voltage.triangle_pair

#check @Cover.RM.small
#print axioms Cover.RM.small

#check @Cover.Voltage.real_classification
#print axioms Cover.Voltage.real_classification

#check @Cover.RM.maximum
#print axioms Cover.RM.maximum

#check @Cover.RM.fixed
#print axioms Cover.RM.fixed

#check @Cover.RM.fixed_limit
#print axioms Cover.RM.fixed_limit

#check @Cover.RM.stability
#print axioms Cover.RM.stability

#check @Cover.Voltage.Bands.order_gap
#print axioms Cover.Voltage.Bands.order_gap

#check @Cover.Voltage.Bands.boosted_values
#print axioms Cover.Voltage.Bands.boosted_values

#check @Cover.Voltage.Strip.InFamily.sound
#print axioms Cover.Voltage.Strip.InFamily.sound

#check @Cover.Voltage.Strip.unbounded_order
#print axioms Cover.Voltage.Strip.unbounded_order

#check @Cover.Voltage.Strip.InFamily.upper
#print axioms Cover.Voltage.Strip.InFamily.upper

#check @Cover.Voltage.Strip.family_supremum
#print axioms Cover.Voltage.Strip.family_supremum

#check @Cover.Voltage.thin_iff
#print axioms Cover.Voltage.thin_iff

#check @Cover.Voltage.Wired.solve
#print axioms Cover.Voltage.Wired.solve

#check @Cover.Voltage.Wired.Harmonic.minimum
#print axioms Cover.Voltage.Wired.Harmonic.minimum

#check @Cover.Voltage.Wired.solve_components
#print axioms Cover.Voltage.Wired.solve_components
#check @Cover.Voltage.Wired.Boundary.positive_on
#print axioms Cover.Voltage.Wired.Boundary.positive_on
#check @Cover.Voltage.Wired.Harmonic.cut_flux
#print axioms Cover.Voltage.Wired.Harmonic.cut_flux
#check @Cover.Voltage.Wired.Harmonic.outward
#print axioms Cover.Voltage.Wired.Harmonic.outward
#check @Cover.Voltage.Wired.UnitFlow.sink
#print axioms Cover.Voltage.Wired.UnitFlow.sink
#check @Cover.Voltage.Wired.flow_minimum
#print axioms Cover.Voltage.Wired.flow_minimum
#check @Cover.Voltage.Wired.Harmonic.thomson
#print axioms Cover.Voltage.Wired.Harmonic.thomson

#check @Cover.Voltage.Slabs.root_and_high
#print axioms Cover.Voltage.Slabs.root_and_high

#check @Cover.Voltage.Slabs.sparse_contacts
#print axioms Cover.Voltage.Slabs.sparse_contacts

#check @Cover.Voltage.Slabs.reduction
#print axioms Cover.Voltage.Slabs.reduction

#check @Cover.Voltage.Slabs.maximal_current
#print axioms Cover.Voltage.Slabs.maximal_current

#check @Cover.Voltage.Slabs.both_maxima
#print axioms Cover.Voltage.Slabs.both_maxima

#check @Cover.Voltage.Slabs.two_sides
#print axioms Cover.Voltage.Slabs.two_sides

#check @Cover.Voltage.Slabs.separated_slab
#print axioms Cover.Voltage.Slabs.separated_slab

#check @Cover.Voltage.Slabs.long_slab
#print axioms Cover.Voltage.Slabs.long_slab

#check @Cover.Voltage.Slabs.stack_ratio
#print axioms Cover.Voltage.Slabs.stack_ratio

#check @Cover.Voltage.Wired.free_unit
#print axioms Cover.Voltage.Wired.free_unit

#check @Cover.Voltage.Wired.iterate
#print axioms Cover.Voltage.Wired.iterate

#check @Cover.Voltage.Five.blocked_value
#print axioms Cover.Voltage.Five.blocked_value

#check @Cover.Voltage.Five.blocked_subset
#print axioms Cover.Voltage.Five.blocked_subset

#check @Cover.Voltage.Five.detour_value
#print axioms Cover.Voltage.Five.detour_value

#check @Cover.Voltage.Five.wired_five
#print axioms Cover.Voltage.Five.wired_five

#check @Cover.Voltage.Strip.sharp_strip
#print axioms Cover.Voltage.Strip.sharp_strip

#check @Cover.Voltage.Parallel.decorated_path
#print axioms Cover.Voltage.Parallel.decorated_path

#check @Cover.RM.partition
#print axioms Cover.RM.partition

#check @Cover.RM.parallel
#print axioms Cover.RM.parallel

#check @Cover.Law.target_tail
#print axioms Cover.Law.target_tail

#check @Cover.Law.mean_cover_bound
#print axioms Cover.Law.mean_cover_bound

#check @Cover.Law.tetali
#print axioms Cover.Law.tetali

#check @Cover.Law.packing_time
#print axioms Cover.Law.packing_time

#check @Cover.RM.cover
#print axioms Cover.RM.cover

#check @Cover.heap_witness
#print axioms Cover.heap_witness

#check @Cover.Voltage.walk_criteria
#print axioms Cover.Voltage.walk_criteria

#check @Cover.Voltage.pole_values
#print axioms Cover.Voltage.pole_values

#check @Cover.Voltage.pole_example
#print axioms Cover.Voltage.pole_example

#check @Cover.Voltage.pole_decomposition
#print axioms Cover.Voltage.pole_decomposition

#check @Cover.Voltage.Split.balanced
#print axioms Cover.Voltage.Split.balanced

#check @Cover.Voltage.Split.full_drop
#print axioms Cover.Voltage.Split.full_drop

#check @Cover.Voltage.resistance_le_distance
#print axioms Cover.Voltage.resistance_le_distance

#check @Cover.Voltage.three_halves_real
#print axioms Cover.Voltage.three_halves_real

#check @Cover.Voltage.five_real
#print axioms Cover.Voltage.five_real

#check @Cover.Voltage.Slabs.extend_ranked
#print axioms Cover.Voltage.Slabs.extend_ranked

#check @Cover.Voltage.Slabs.marks_degree
#print axioms Cover.Voltage.Slabs.marks_degree

#check @Cover.Voltage.Slabs.large_boundary
#print axioms Cover.Voltage.Slabs.large_boundary

#check @Cover.Voltage.Slabs.power_slab
#print axioms Cover.Voltage.Slabs.power_slab

#check @Cover.Voltage.Bands.join_values
#print axioms Cover.Voltage.Bands.join_values

#check @Cover.Voltage.Bands.gap_identity
#print axioms Cover.Voltage.Bands.gap_identity

#check @Cover.Voltage.Bands.named_cost
#print axioms Cover.Voltage.Bands.named_cost

#check @Cover.Voltage.strict_end
#print axioms Cover.Voltage.strict_end

#check @Cover.Voltage.Strip.all_labels
#print axioms Cover.Voltage.Strip.all_labels

#check @Cover.Voltage.Strip.farey_capacity
#print axioms Cover.Voltage.Strip.farey_capacity

#check @Cover.Voltage.Strip.plant_exact
#print axioms Cover.Voltage.Strip.plant_exact

#check @Cover.Voltage.Strip.c_closed
#print axioms Cover.Voltage.Strip.c_closed

#check @Cover.Voltage.Five.local_minimum
#print axioms Cover.Voltage.Five.local_minimum

#check @Cover.Voltage.Five.source_union
#print axioms Cover.Voltage.Five.source_union

#check @Cover.Voltage.Five.sink_union
#print axioms Cover.Voltage.Five.sink_union

#check @Cover.Voltage.Five.front_minimum
#print axioms Cover.Voltage.Five.front_minimum

#check @Cover.Voltage.Parallel.Merge.distance_series
#print axioms Cover.Voltage.Parallel.Merge.distance_series

#check @Cover.Voltage.Parallel.Merge.resistance_series
#print axioms Cover.Voltage.Parallel.Merge.resistance_series

#check @Cover.Voltage.Parallel.Merge.series_exclusion
#print axioms Cover.Voltage.Parallel.Merge.series_exclusion

#check @Cover.Voltage.Parallel.Merge.distance_parallel
#print axioms Cover.Voltage.Parallel.Merge.distance_parallel

#check @Cover.Voltage.Parallel.Merge.capacity_parallel
#print axioms Cover.Voltage.Parallel.Merge.capacity_parallel

#check @Cover.Heap.tree_diameter
#print axioms Cover.Heap.tree_diameter

#check @Cover.Heap.tree_cover
#print axioms Cover.Heap.tree_cover

#check @Cover.Heap.tree_hit
#print axioms Cover.Heap.tree_hit

#check @Cover.Law.matthews_point
#print axioms Cover.Law.matthews_point

#check @Cover.Law.commute_all
#print axioms Cover.Law.commute_all

#check @Cover.Law.resistance_triangle
#print axioms Cover.Law.resistance_triangle

#check @Cover.Law.normalized
#print axioms Cover.Law.normalized

#check @Cover.Law.survival_eq
#print axioms Cover.Law.survival_eq

#check @Cover.Law.sums
#print axioms Cover.Law.sums

#check @Cover.Law.kemeny
#print axioms Cover.Law.kemeny

#check @Cover.Law.direction
#print axioms Cover.Law.direction

#check @Cover.Law.target_off
#print axioms Cover.Law.target_off

#check @Cover.Law.symmetric_R
#print axioms Cover.Law.symmetric_R

#check @Cover.Voltage.Bands.order_lower
#print axioms Cover.Voltage.Bands.order_lower

#check @Cover.Voltage.Bands.order_upper
#print axioms Cover.Voltage.Bands.order_upper

#check @Cover.Voltage.valid_iff
#print axioms Cover.Voltage.valid_iff

#check @Cover.Voltage.end_bound
#print axioms Cover.Voltage.end_bound

#check @Cover.RM.original
#print axioms Cover.RM.original
#check @Cover.RM.executive
#print axioms Cover.RM.executive

#check @Cover.RM.marked_upper
#print axioms Cover.RM.marked_upper

#check @Cover.Law.floor_packing
#print axioms Cover.Law.floor_packing

#check @Cover.Law.diameter_time
#print axioms Cover.Law.diameter_time
