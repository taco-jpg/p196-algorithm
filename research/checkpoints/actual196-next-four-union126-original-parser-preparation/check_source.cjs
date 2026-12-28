"use strict";
function checkParserPreparation(T,H){
 const checks=[],C=(name,value)=>checks.push({name,pass:value===true});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),J=n=>JSON.parse(T[n]);
 const current=T["native_transcript_parser.cjs"],base=T["baseline_parser"],a=J("PARSER_ADAPTATION.json"),s=J("STATIC_INPUTS.json"),c=J("PARSER_CONTRACT.json"),scope=J("native_scope"),full=J("native_full_types"),union=J("provider_union"),old=J("baseline_static");
 C("whole current parser",eq(H(current),c.parser_pin)&&eq(H(current),a.current_pin));
 C("whole fixed static",eq(H(T["STATIC_INPUTS.json"]),c.static_packet_pin));
 C("whole baseline parser",eq(H(base),a.baseline_pin));
 C("literal generic prefix",current.slice(0,25151)===base.slice(0,25151)&&eq(H(current.slice(0,25151)),c.generic_prefix_pin));
 let forward=base,inverse=current;
 for(const f of a.frames){C("forward frame "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
 for(const f of a.frames.slice().reverse()){C("inverse frame "+f.id,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
 C("exact whole reversible delta",forward===current&&inverse===base&&a.frames.length===9);
 C("current four nine twelve counts",eq(s.fixed_counts,{modules:4,endpoints:9,native_stages:12,retained_providers:126,prospective_modules:130})&&eq(c.fixed_counts,s.fixed_counts));
 C("actual native source",s.source_core==="9d803febb3cec0ece9cabbc2f5b2d4952626a74b"&&c.current_native_source===s.source_core&&c.current_native_source_tree==="97bc8f16265882e0e5b7871868f7fd07c4a49b29");
 C("complete native scope",eq(s.scope_template,scope));
 C("complete nine types",eq(s.fullTypes,full)&&full.modules.length===4&&full.new_endpoint_count===9);
 C("complete126 old objects",Object.keys(s.expectedOldObjects).length===126&&eq(s.expectedOldObjects,old.expectedOldObjects)&&eq(s.expectedOldObjects,Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]))));
 C("same selected union",eq(s.provider_union_pin,H(T["provider_union"]))&&eq(s.provider_union_pin,old.provider_union_pin));
 C("native controller pin",eq(s.controller_pin,H(T["native_controller"])));
 C("literal strict stage and checker",eq(s.native_stage_pin,old.native_stage_pin)&&s.expectedCheckerSha256===old.expectedCheckerSha256);
 C("exact five future freeze fields",eq(s.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("current workflow name",T["native_workflow"].startsWith("name: "+s.expected_workflow_name+"\n"));
 for(const [role,name]of Object.entries(s.expected_step_names))C("current actual workflow step "+role,T["native_workflow"].includes("- name: "+name+"\n"));
 C("bound wrapper pin constant",current.includes("const NEXT_FOUR_STATIC_PIN = "+JSON.stringify(c.static_packet_pin)+";"));
 C("one generic invocation",current.split("base = verifyNativeTranscript({").length-1===1);
 C("guard before generic",current.indexOf('if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed");')<current.indexOf("base = verifyNativeTranscript({"));
 C("exact two-field terminalPin",current.includes('check("actual_terminal_pin", H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256}));')&&eq(J("ACTUAL_INPUT_TEMPLATE.json").terminalPin,{bytes:null,sha256:null}));
 C("complete saved original Git pin",current.includes("suppliedOrigin.git_blob === terminal.git_blob")&&current.includes("suppliedCommit.tree.sha === suppliedOrigin?.tree"));
 C("invalid input zero accepted authority",current.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&current.includes("const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];"));
 C("full four admissions twelve stages",current.includes("base.verified_accepted_modules.length === 4 && base.native_stage_count === 12")&&current.includes("all_selected_modules_admitted:valid && accepted.length === 4"));
 C("schema caller aligned",J("ACTUAL_INPUT_TEMPLATE.json").schema==="p196-next-four-union126-original-input-v1"&&current.includes('input.schema !== "p196-next-four-union126-original-input-v1"'));
 C("runner current export",T["run_parser.mjs"].includes("verifyNextFourNativeTranscript(input,decode")&&!T["run_parser.mjs"].includes("verifyTask42"));
 C("runner separates original and exclusive result",T["run_parser.mjs"].includes("input.log = decode(args[1]);")&&T["run_parser.mjs"].includes('flag:"wx"'));
 C("no parser I/O or native import",!/\b(?:fetch|require|import|execSync|spawnSync)\s*\(/.test(current));
 C("no original or synthetic invocation",c.current_actual_original_invocations===0&&c.current_synthetic_parser_invocations===0&&a.actual_original_invocations===0&&a.synthetic_parser_invocations===0);
 C("old original closed accounting",c.prior_originals_closed.some(r=>r.run_id===52305013482&&r.original===1&&r.wrapper_entries===2&&r.generic_validator_entries===1&&r.all_closed===true));
 return{schema:"p196-next-four-parser-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,actual_original_invocations:0,synthetic_parser_invocations:0,accepted_proof_replays:0,native_processes:0};
}
module.exports={checkParserPreparation};
