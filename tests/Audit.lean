import Contract

/- Complete public declarations and their transitive axioms. -/

-- P73
#check @P73.solution
#print axioms P73.solution

-- P73Answers
#print P73.best
#print axioms P73.best
#print P73.minimum?
#print axioms P73.minimum?
#print P73.numBest
#print axioms P73.numBest
#check @P73.mem_family
#print axioms P73.mem_family
#check @P73.no_minimum_iff
#print axioms P73.no_minimum_iff
#check @P73.minimum_iff
#print axioms P73.minimum_iff
#check @P73.best_filter
#print axioms P73.best_filter
#check @P73.numBest_eq
#print axioms P73.numBest_eq
#check @P73.whole_window
#print axioms P73.whole_window
#check @P73.single_step
#print axioms P73.single_step
#check @P73.single_coeff
#print axioms P73.single_coeff
#check @P73.saturated_family
#print axioms P73.saturated_family
#check @P73.saturated_poly
#print axioms P73.saturated_poly

-- P73Binary
#print P73.readBits
#print axioms P73.readBits
#print P73.clip
#print axioms P73.clip
#print P73.step
#print axioms P73.step
#print P73.scan
#print axioms P73.scan
#check @P73.step_clip
#print axioms P73.step_clip
#check @P73.scan_spec
#print axioms P73.scan_spec
#check @P73.scan_bounded
#print axioms P73.scan_bounded
#print P73.answer
#print axioms P73.answer
#check @P73.answer_eq
#print axioms P73.answer_eq
#check @P73.answer_correct
#print axioms P73.answer_correct

-- P73Controls
#check @P73.r13_adjacent
#print axioms P73.r13_adjacent
#check @P73.endpoint_control
#print axioms P73.endpoint_control
#check @P73.half_turn
#print axioms P73.half_turn
#check @P73.one_source_control
#print axioms P73.one_source_control
#print P73.ExactFailures
#print axioms P73.ExactFailures
#check @P73.exact_control
#print axioms P73.exact_control
#check @P73.full_window_control
#print axioms P73.full_window_control
#check @P73.short_period_count
#print axioms P73.short_period_count

-- P73Cost
#print P73.width
#print axioms P73.width
#check @P73.width_le
#print axioms P73.width_le
#check @P73.dp_width
#print axioms P73.dp_width
#check @P73.diagonal_width
#print axioms P73.diagonal_width
#print P73.additions
#print axioms P73.additions
#check @P73.additions_le
#print axioms P73.additions_le
#print P73.outputWidth
#print axioms P73.outputWidth
#check @P73.output_le
#print axioms P73.output_le
#print P73.bitColumns
#print axioms P73.bitColumns
#check @P73.bitColumns_le
#print axioms P73.bitColumns_le

-- P73Count
#print P73.State
#print axioms P73.State
#print P73.States
#print axioms P73.States
#print P73.lastBit
#print axioms P73.lastBit
#print P73.Shift
#print axioms P73.Shift
#print P73.Legal
#print axioms P73.Legal
#print P73.Closed
#print axioms P73.Closed
#print P73.blocks
#print axioms P73.blocks
#print P73.readHead
#print axioms P73.readHead
#check @P73.head_blocks
#print axioms P73.head_blocks
#check @P73.closed_recovery
#print axioms P73.closed_recovery
#check @P73.charged_bit
#print axioms P73.charged_bit
#check @P73.legal_block
#print axioms P73.legal_block
#check @P73.closed_blocks
#print axioms P73.closed_blocks
#print P73.transfer
#print axioms P73.transfer
#print P73.family
#print axioms P73.family
#print P73.poly
#print axioms P73.poly
#print P73.trajectories
#print axioms P73.trajectories
#check @P73.trace_valid
#print axioms P73.trace_valid
#check @P73.product_blocks
#print axioms P73.product_blocks
#check @P73.poly_eq_trace
#print axioms P73.poly_eq_trace
#check @P73.coeff_count
#print axioms P73.coeff_count

-- P73DP
#print P73.inputs
#print axioms P73.inputs
#print P73.outputs
#print axioms P73.outputs
#check @P73.input_count
#print axioms P73.input_count
#check @P73.output_count
#print axioms P73.output_count
#check @P73.state_count
#print axioms P73.state_count
#print P73.dp
#print axioms P73.dp
#check @P73.dp_eq
#print axioms P73.dp_eq
#check @P73.dp_support
#print axioms P73.dp_support
#check @P73.dp_bound
#print axioms P73.dp_bound
#print P73.coefficient
#print axioms P73.coefficient
#check @P73.family_empty
#print axioms P73.family_empty
#check @P73.zero_poly
#print axioms P73.zero_poly
#check @P73.coefficient_eq
#print axioms P73.coefficient_eq
#check @P73.coefficient_count
#print axioms P73.coefficient_count
#check @P73.coefficient_bound
#print axioms P73.coefficient_bound
#check @P73.coefficient_positive
#print axioms P73.coefficient_positive

-- P73Flat
#check @P73.exact_ceil
#print axioms P73.exact_ceil
#check @P73.best_flat
#print axioms P73.best_flat
#check @P73.best_binomial
#print axioms P73.best_binomial

-- P73Graph
#print P73.Walk
#print axioms P73.Walk
#print P73.dist
#print axioms P73.dist
#check @P73.Walk.bound
#print axioms P73.Walk.bound
#check @P73.walk_budget
#print axioms P73.walk_budget
#check @P73.walk_reaches
#print axioms P73.walk_reaches
#check @P73.dist_walk
#print axioms P73.dist_walk
#check @P73.dist_le_iff
#print axioms P73.dist_le_iff
#print P73.ceilQ
#print axioms P73.ceilQ
#check @P73.ceilQ_le
#print axioms P73.ceilQ_le
#check @P73.dist_eq
#print axioms P73.dist_eq
#check @P73.order_gt
#print axioms P73.order_gt
#check @P73.val_one
#print axioms P73.val_one
#check @P73.adj_ne
#print axioms P73.adj_ne
#check @P73.adjacent_iff
#print axioms P73.adjacent_iff
#check @P73.short_arc
#print axioms P73.short_arc
#print P73.anchor
#print axioms P73.anchor
#check @P73.uniform_edge
#print axioms P73.uniform_edge

-- P73Min
#check @P73.win_le
#print axioms P73.win_le
#print P73.balanced
#print axioms P73.balanced
#check @P73.total_windows
#print axioms P73.total_windows
#check @P73.lower_bound
#print axioms P73.lower_bound
#check @P73.carry
#print axioms P73.carry
#check @P73.telescope
#print axioms P73.telescope
#print P73.enum
#print axioms P73.enum
#check @P73.weight_range
#print axioms P73.weight_range
#check @P73.weight_balanced
#print axioms P73.weight_balanced
#check @P73.valid_balanced
#print axioms P73.valid_balanced
#check @P73.size_iff
#print axioms P73.size_iff
#check @P73.empty_of_excess
#print axioms P73.empty_of_excess
#check @P73.least_size
#print axioms P73.least_size

-- P73Period
#check @P73.periodic_gcd
#print axioms P73.periodic_gcd
#check @P73.slide
#print axioms P73.slide
#print P73.Flat
#print axioms P73.Flat
#check @P73.flat_period
#print axioms P73.flat_period
#print P73.shrink
#print axioms P73.shrink
#print P73.expand
#print axioms P73.expand
#check @P73.shrink_expand
#print axioms P73.shrink_expand
#check @P73.expand_shrink
#print axioms P73.expand_shrink
#check @P73.expand_nat
#print axioms P73.expand_nat
#check @P73.sum_repeated
#print axioms P73.sum_repeated
#check @P73.win_expand
#print axioms P73.win_expand

-- P73Run
#print P73.readCap
#print axioms P73.readCap
#check @P73.readCap_eq
#print axioms P73.readCap_eq
#print P73.run
#print axioms P73.run
#check @P73.run_eq
#print axioms P73.run_eq
#check @P73.run_correct
#print axioms P73.run_correct

-- P73Schedule
#print P73.slots
#print axioms P73.slots
#check @P73.slots_eq
#print axioms P73.slots_eq
#print P73.writes
#print axioms P73.writes
#check @P73.writes_le
#print axioms P73.writes_le
#print P73.liveColumns
#print axioms P73.liveColumns
#check @P73.pair_fits
#print axioms P73.pair_fits
#check @P73.liveColumns_le
#print axioms P73.liveColumns_le
#print P73.written
#print axioms P73.written
#check @P73.written_over
#print axioms P73.written_over
#check @P73.written_le
#print axioms P73.written_le
#print P73.returnedWidth
#print axioms P73.returnedWidth
#check @P73.returned_eq
#print axioms P73.returned_eq
#print P73.tableColumns
#print axioms P73.tableColumns
#check @P73.tableColumns_le
#print axioms P73.tableColumns_le

-- P73Store
#print P73.Store
#print axioms P73.Store
#print P73.prepend
#print axioms P73.prepend
#print P73.tab
#print axioms P73.tab
#print P73.fetch
#print axioms P73.fetch
#check @P73.fetch_tab
#print axioms P73.fetch_tab
#print P73.leafCount
#print axioms P73.leafCount
#check @P73.leaves
#print axioms P73.leaves
#print P73.total
#print axioms P73.total
#check @P73.total_eq
#print axioms P73.total_eq
#print P73.mass
#print axioms P73.mass
#check @P73.mass_eq
#print axioms P73.mass_eq
#print P73.before
#print axioms P73.before
#check @P73.before_shift
#print axioms P73.before_shift
#check @P73.before_unique
#print axioms P73.before_unique
#print P73.fromTwo
#print axioms P73.fromTwo
#check @P73.fromTwo_eq
#print axioms P73.fromTwo_eq

-- P73Table
#print P73.Layer
#print axioms P73.Layer
#print P73.cell
#print axioms P73.cell
#print P73.makeLayer
#print axioms P73.makeLayer
#check @P73.cell_makeLayer
#print axioms P73.cell_makeLayer
#print P73.baseLayer
#print axioms P73.baseLayer
#print P73.advance
#print axioms P73.advance
#print P73.layers
#print axioms P73.layers
#check @P73.cell_layers
#print axioms P73.cell_layers
#check @P73.stored_width
#print axioms P73.stored_width
#print P73.diag
#print axioms P73.diag
#check @P73.diag_eq
#print axioms P73.diag_eq
#print P73.allCoeffs
#print axioms P73.allCoeffs
#check @P73.allCoeffs_eq
#print axioms P73.allCoeffs_eq

-- P73Trace
#check @P73.trace_anchored
#print axioms P73.trace_anchored

-- P73Window
#print P73.Good
#print axioms P73.Good
#print P73.selected
#print axioms P73.selected
#check @P73.good_iff_adjacent
#print axioms P73.good_iff_adjacent
#print P73.perm
#print axioms P73.perm
#print P73.Word
#print axioms P73.Word
#print P73.relabel
#print axioms P73.relabel
#print P73.weight
#print axioms P73.weight
#print P73.win
#print axioms P73.win
#print P73.Valid
#print axioms P73.Valid
#check @P73.bit_relabel
#print axioms P73.bit_relabel
#check @P73.weight_relabel
#print axioms P73.weight_relabel
#check @P73.win_card
#print axioms P73.win_card
#check @P73.good_iff_windows
#print axioms P73.good_iff_windows
#print P73.Geometry
#print axioms P73.Geometry
#print P73.Enumeration
#print axioms P73.Enumeration
#print P73.Bounds
#print axioms P73.Bounds
#print P73.Solver
#print axioms P73.Solver
#print P73.Columns
#print axioms P73.Columns
#print P73.geometry
#print axioms P73.geometry
#print P73.boundaries
#print axioms P73.boundaries
open private P73.layer_jump from P73Graph
#check @P73.layer_jump
#print axioms P73.layer_jump
open private P73.ceil_mono from P73Graph
#check @P73.ceil_mono
#print axioms P73.ceil_mono
open private P73.ceil_separate from P73Graph
#check @P73.ceil_separate
#print axioms P73.ceil_separate
open private P73.via from P73Trace
#print P73.via
#print axioms P73.via
open private P73.via_cons from P73Trace
#check @P73.via_cons
#print axioms P73.via_cons
open private P73.path_power from P73Trace
#check @P73.path_power
#print axioms P73.path_power
open private P73.snoc_roll from P73Trace
#check @P73.snoc_roll
#print axioms P73.snoc_roll
open private P73.anchored_fin from P73Trace
#check @P73.anchored_fin
#print axioms P73.anchored_fin
open private P73.enum_succ from P73Trace
#check @P73.enum_succ
#print axioms P73.enum_succ
open private P73.mul_inv from P73Window
#check @P73.mul_inv
#print axioms P73.mul_inv
open private P73.perm_displ from P73Window
#check @P73.perm_displ
#print axioms P73.perm_displ
