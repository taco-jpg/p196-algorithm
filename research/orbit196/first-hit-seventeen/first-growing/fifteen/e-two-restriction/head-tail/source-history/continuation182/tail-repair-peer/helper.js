{
  "schema": "p196.focused-measured111-tail-peer-helper.v1",
  "status": "METADATA_ONLY_NO_NATIVE",
  "checker": "function checkTailRepair(c,d,t,basis,H,E){\n const out=[];const check=(id,ok,detail)=>out.push({id,status:ok?\"PASS\":\"FAIL\",detail});\n const pinEq=(a,b)=>a&&b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;\n const src=c.source.complete_source,old=c.original_source.complete_source;\n check(\"current-source-pin\",pinEq(H(src),c.source.source),c.source.source);\n check(\"original-source-pin\",pinEq(H(old),c.original_source.source),c.original_source.source);\n check(\"delta-current-bytes\",d.current_source.complete_source===src&&pinEq(d.current_source,c.source.source));\n check(\"delta-original-bytes\",d.old_source.complete_source===old&&pinEq(d.old_source,c.original_source.source));\n check(\"two-edits\",d.edits.length===2);\n let f=old,r=src;\n for(const [i,e]of d.edits.entries()){\n  check(\"forward-unique-\"+i,f.split(e.old).length===2,e.label);f=f.replace(e.old,e.new);\n }\n for(const [i,e]of d.edits.slice().reverse().entries()){\n  check(\"reverse-unique-\"+i,r.split(e.new).length===2,e.label);r=r.replace(e.new,e.old);\n }\n check(\"forward-exact\",f===src);check(\"reverse-exact\",r===old);\n const od=E(old),nd=E(src),changed=new Set([\"fifteen_edge\",\"refine_fifteen_e_two_head_tail\"]);\n check(\"declarations-twelve\",od.length===12&&nd.length===12);\n for(let i=0;i<nd.length;i++){\n  const a=od[i],z=nd[i];\n  check(\"header-\"+z.name,a?.name===z.name&&a?.kind===z.kind&&a?.visibility===z.visibility&&a?.header===z.header,z.header_pin);\n  check(\"body-disposition-\"+z.name,changed.has(z.name)?a.complete_text!==z.complete_text:a.complete_text===z.complete_text,{changed:changed.has(z.name),pin:z.complete_pin});\n  const claimed=c.source.declarations[i];\n  check(\"current-declaration-binding-\"+z.name,claimed?.name===z.name&&claimed.complete_text===z.complete_text&&pinEq(claimed.complete_pin,z.complete_pin));\n }\n const lines=(x,re)=>x.split(\"\\n\").filter(l=>re.test(l));\n check(\"imports-identical\",JSON.stringify(lines(src,/^import /))===JSON.stringify(lines(old,/^import /)));\n check(\"options-identical\",JSON.stringify(lines(src,/^set_option /))===JSON.stringify(lines(old,/^set_option /)));\n check(\"axiom-print-order-identical\",JSON.stringify(lines(src,/^#print axioms /))===JSON.stringify(lines(old,/^#print axioms /)));\n check(\"target-source\",pinEq(t.source,c.source.source));\n check(\"target-imports\",JSON.stringify(t.imports)===JSON.stringify(lines(src,/^import /).map(l=>l.slice(7))));\n const endpoints=lines(src,/^#print axioms /).map(l=>c.source.namespace+\".\"+l.slice(14));\n check(\"two-exact-exports\",endpoints.length===2&&JSON.stringify(endpoints)===JSON.stringify(t.ordered_public_endpoints));\n check(\"audit-order\",JSON.stringify(endpoints)===JSON.stringify(t.ordered_audit_endpoints));\n for(const ep of t.ordered_endpoint_headers){\n  const z=nd.find(x=>c.source.namespace+\".\"+x.name===ep.name);\n  check(\"target-header-\"+ep.name,z&&z.header===ep.header&&pinEq(H(ep.header),ep.header_pin)&&pinEq(z.complete_pin,ep.complete_declaration_pin));\n }\n check(\"current-native-zero\",t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.current_operation_native_entries===0&&t.prior_native_calls===0);\n check(\"old-result-pin\",pinEq(H(c.original_failure.complete_result_utf8),c.original_failure.result));\n check(\"old-log-pin\",pinEq(H(c.original_failure.complete_log_utf8),c.original_failure.log));\n const result=JSON.parse(c.original_failure.complete_result_utf8);\n check(\"old-failure-status\",result.status===\"FAILED_STRICT\"&&result.proof_invocations===1);\n check(\"old-failure-source\",pinEq(result.target.source,c.original_source.source));\n check(\"old-only-strict\",result.stages.length===1&&result.stages[0].name===\"strict-build\"&&result.stages[0].exit_code===1);\n check(\"old-two-measured-sites\",c.original_failure.complete_log_utf8.includes(\":54:47: error: omega\")&&c.original_failure.complete_log_utf8.includes(\":310:8: error: type mismatch\"));\n check(\"old-rejected-sorry-retained\",c.original_failure.complete_log_utf8.includes(\"sorryAx\")&&c.original_failure.accepted_object===null);\n for(const doc of c.complete_defining_documents)check(\"defining-doc-pin-\"+doc.module,pinEq(H(doc.complete_source),doc.source));\n const sd=c.standard_arithmetic_document;\n check(\"standard-doc-pin\",pinEq(H(sd.complete_source),sd.source));\n check(\"standard-version\",sd.locator.repository===\"leanprover/lean4\"&&sd.locator.ref===\"v4.19.0\");\n for(const s of sd.selected_interfaces){\n  check(\"standard-api-\"+s.qualified_name,sd.complete_source.slice(s.start,s.end).trim()===s.complete_text&&pinEq(H(s.complete_text),s.complete_pin)&&pinEq(H(s.header),s.header_pin));\n }\n for(const imp of t.current_import_bindings){\n  const found=basis.find(x=>x.module===imp.module);\n  check(\"accepted-direct-source-\"+imp.module,found&&pinEq(found.source,imp.source));\n  check(\"accepted-direct-object-\"+imp.module,found&&pinEq(found.object,imp.object));\n }\n check(\"fresh-target-not-accepted\",!basis.some(x=>x.module===t.module));\n check(\"exact-fifteen-edge-call\",src.includes(\"fifteen_edge m ell (r 8) hm hell hsum he\"));\n check(\"alias-definition-and-change\",src.includes(\"let m := DecimalDigits.carry r (R-7)\")&&src.includes(\"change r 7=5+9*m at h7\"));\n check(\"preserve-record-exact\",od.find(x=>x.name===\"FifteenETwoHeadTailFrame\").complete_text===nd.find(x=>x.name===\"FifteenETwoHeadTailFrame\").complete_text);\n check(\"blocked-original-qualified-separately\",c.unchanged_blocked_consumer.source.blob===\"333a9c0535ed43b9cb45ff0b7fc3b6a20b372a74\"&&c.unchanged_blocked_consumer.status===\"ROOT_REPORTED_ORIGINAL111_BLOCKED_ZERO_NATIVE_ENTRIES\");\n return {kind:\"FOCUSED_CURRENT_TWO_PROOF_DELTA_METADATA\",checks:out,count:out.length,passed:out.filter(x=>x.status===\"PASS\").length,failed:out.filter(x=>x.status===\"FAIL\")};\n}",
  "function_dependencies": {
    "identity": {
      "blob": "0fb8e5a85d562efffaa854fbafbd40f34dff4ca1",
      "field": "text_identity"
    },
    "declaration_parser": {
      "blob": "86868246bf20181f62709a537aded2254968a747",
      "field": "functions.declaration_parser"
    }
  },
  "inputs": {
    "capsule": {
      "blob": "058ad1beccf8eec0b6d073f96677c524c604616f",
      "sha256": "08de390455e41f4bce2cebf450ad713822bfdfea136e8e2cfefda5e5ac0e9bc7",
      "bytes": 551186
    },
    "delta": {
      "blob": "d285c4228b2f735af2e9fded4ba6eee4be437483",
      "sha256": "db21adf28ccb1c43ac2edbb7e59842c73054337a313d92562b2ee3693d85981c",
      "bytes": 58429
    },
    "target": {
      "blob": "0fffe81f8475ac03cd42193a01ff8f6b98f5444d",
      "sha256": "d90cd7a32c6b48806d4b7fb67b505abf3ef44b614ea2a4aa134b3084be455df0",
      "bytes": 10362
    },
    "accepted_basis": {
      "blob": "6252d7b6f83f32ddb43c73089525f2ac0cba05cb",
      "sha256": "60f5421926a097b74a8e8edd2ed6da036e084401cd58d2ee848adbe1a7e36b98",
      "bytes": 1950760
    }
  },
  "operation": "One focused85-binding evaluation; no old441/full-provider/proof/codec/inverse reproduction."
}
