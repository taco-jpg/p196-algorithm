# TenFourFive outer-delimiter repair

Root found one unmatched outer parenthesis in both complete public types while inspecting a proposed direct consumer. The source and literal audit from 53d296 are preserved unchanged at their original origins. An independent stack scan reproduces exactly one unmatched opening parenthesis at raw-type character offset 500, with no mismatched closing delimiters.

The successor inserts exactly one closing parenthesis immediately before `:= by` in each file. Both complete forward and inverse substitutions reproduce the full files. All 17 declaration proof bodies, the 16 other declarations, all 13 caller arguments and their order, every incoming branch predicate, imports, options, and axiom prints remain exact. The current literal audit and source raw types are identical: 2,368 bytes raw and 2,362 bytes trimmed.

This repair changes syntax delimiters, not any arithmetic fact or witness. No accepted scalar diagnostic or proof was rerun. The current 81 static preservation checks include complete file inverses, all declaration bodies, all callers, and delimiter stacks. These checks are not Lean parsing or native execution. The prior genuine static review is preserved as history, and the current successor requires its own genuine incremental review and native check.

The narrow task performs no original endpoint request, binary read, production intake, validator invocation, native command, or reference mutation. Root retains the native lane. R126 is the independent successor reviewer.
