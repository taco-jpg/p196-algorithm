# Reproduce independent changed-H review

Read every UTF-8 input blob named in checks/INPUTS.json. Verify its full bytes, SHA256 and Git blob identity. Build I with those exact symbolic keys. Run the published checks/review_changed_h.js as Function("I", checker)(I), serialize JSON.stringify(report,null,2)+"\n", and compare against checks/REPORT.json byte-exactly. Expected selected total:1199/1199. This is a source-data reader, not a Lean parser/elaborator.

The original1196/1199 observer checker/report are preserved under history/. The three failures concern overly generic metadata scope-label expectations; all full predicate bodies were already retained. The candidate source, public/full audits and author metadata were unchanged.

The original author1276 report was reproduced using the exact helper record1ec2fae739b73decb109f9881a90dce657ecb645 and input manifestd67ad815bc1717492a0de90021aad4391db7bac4. See AUTHOR_REPRODUCTION.json. No Lean invocation or evaluated #print axioms output is supplied.
