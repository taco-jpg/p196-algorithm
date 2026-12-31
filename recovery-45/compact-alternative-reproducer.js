return async function(H, sourceRaw, external, mode) {
"use strict";
const S=JSON.parse(sourceRaw),R={},checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=raw=>H.pin(raw);
function need(ok,label){checks.push({label,passed:!!ok});if(!ok)throw Error(label);}
need(S.schema==="p196.public-manifest.framed-compact-selected-rows.SOURCE.v1"&&S.status==="UNSELECTED_SOURCE_ONLY_ALTERNATIVE","exact unselected source schema");
const roles=["history/core.py","current/core.py","history/tests.py","current/tests.py","literal/render.py","literal/stream.py","literal/generated.py","literal/cli.py","literal/validator.py","literal/accounting-current.py","history/accounting-prior.py","reference/maintenance-config.json","context/accounting-extension.json","evidence/correspondence.json","interface/test-map.json","interface/boundary.json","evidence/measurement.json","bootstrap/hash-factory.js","source-check.js","measured/legacy2729.block"];
need(Array.isArray(S.records)&&eq(S.records.map(r=>r.role),roles),"complete exact20 role domain");
for(const r of S.records){
 need(!(r.role in R),"unique role "+r.role);
 const raw=typeof r.complete_utf8==="string"?r.complete_utf8:typeof external==="function"?await external(r.role,r.identity):external[r.role];
 need(typeof raw==="string"&&eq(pin(raw),r.identity),"whole identity "+r.role);R[r.role]=raw;
}
const fixed={"history/core.py":"259ae00101c6519a0151455272eef01ad2b8c8c2","current/core.py":"990f570707cb050e0904678549d9e30b2bf1493f","history/tests.py":"bb85e56c0e980ecadf1cf3f8a06d59446640d186","current/tests.py":"0568dd8db94aad1d500754f99a115bfdf59c6331","literal/render.py":"2e94d4389cc33f08d7077e29c9d8d47259f8d136","literal/stream.py":"734b84c71a6531985d06bf8f00809f8f05648754","literal/generated.py":"5c1c9319a6a6f4c8eac796b0f02ac849125faabe","literal/cli.py":"ed337df838b73d2d7c177e2bf3c81e16c4382774","literal/validator.py":"4bcca5cfcc775e6c54c844cec361a03cc064e70e","literal/accounting-current.py":"19c6d5eaacbf17018ad4600f62966c19ff6446ec","history/accounting-prior.py":"1ddc6585c91f69b96d9f9fb4746e1f348fcca067"};
for(const [role,blob] of Object.entries(fixed))need(pin(R[role]).git_blob===blob,"fixed body "+role);
const C=JSON.parse(R["evidence/correspondence.json"]);
need(C.pairs.length===2&&C.production_changes===6&&C.test_insertions===1,"two whole pairs/seven exact spans");
for(const pair of C.pairs){
 const before=R[pair.role==="core"?"history/core.py":"history/tests.py"],after=R[pair.role==="core"?"current/core.py":"current/tests.py"];
 need(eq(pin(before),pair.before)&&eq(pin(after),pair.after),"pair whole pins "+pair.role);
 for(const [input,target,list,label] of [[before,after,pair.forward,"forward"],[after,before,pair.inverse,"inverse"]]){
  let made="",cursor=0;
  for(const s of list){
   need(Number.isSafeInteger(s.offset_utf16)&&s.offset_utf16>=cursor&&input.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before,"selected "+label+" "+pair.role+":"+cursor);
   need(H.utf8(input.slice(0,s.offset_utf16)).length===s.offset_utf8,"byte coordinate "+label+" "+pair.role+":"+cursor);
   made+=input.slice(cursor,s.offset_utf16)+s.after;cursor=s.offset_utf16+s.before.length;
  }
  need(made+input.slice(cursor)===target,"complete "+label+" "+pair.role);
 }
}
const before=R["history/core.py"],after=R["current/core.py"],tests0=R["history/tests.py"],tests=R["current/tests.py"];
function funcs(raw){const list=[...raw.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)],out={};for(let i=0;i<list.length;i++)out[list[i][1]]=raw.slice(list[i].index,i+1<list.length?list[i+1].index:raw.length).trimEnd();return out;}
const oldFunctions=funcs(before),newFunctions=funcs(after);
need(Object.keys(oldFunctions).length===13&&Object.keys(newFunctions).length===15,"complete13-to15 function census");
for(const [name,raw] of Object.entries(oldFunctions))if(!["view","splice_records","derive"].includes(name))need(newFunctions[name]===raw,"literal function "+name);
const oldNames=[...tests0.matchAll(/^    def (test[^ (]+)\(/gm)].map(m=>m[1]),names=[...tests.matchAll(/^    def (test[^ (]+)\(/gm)].map(m=>m[1]);
need(oldNames.length===78&&names.length===90&&new Set(names).size===90&&eq(names.slice(0,78),oldNames),"exact78+12 method domain");
const insertion=C.pairs[1].forward[0].after.slice(0,-C.pairs[1].forward[0].before.length);
need(tests.replace(insertion,"")===tests0,"whole literal prior78 source");
for(const [needle,label] of [
 ['MAX_MANIFEST_BYTES = 100663296',"literal96MiB constant"],
 ['need(len(result) <= MAX_MANIFEST_BYTES, "Unchanged 96 MiB manifest limit")',"literal output guard"],
 ['"after_row": L.ident(after[event[4]:event[5]])',"actual diagnostic after-row pin"],
 ['raw == L.render_row(row) or raw == render_compact_row(row, L)',"exact two-form admission"]])need(after.includes(needle),label);
need(R["literal/stream.py"].includes("b'    {\\n'")&&R["literal/stream.py"].includes("ROW_END = re.compile(rb'(?m)^    }(,?)\\n')"),"unchanged stream frame");
need(R["literal/generated.py"].includes('core.view(raw_map, B, L, baseline, [], paths)')&&R["literal/generated.py"].includes('core.splice_records(state["map"], replacements, appends, B, L)'),"shared generated capture/splice boundary");
need(R["literal/generated.py"].includes('A.MAX_CORRECTIONS == 3')&&R["literal/generated.py"].includes('actual_size == len(result["map"])'),"literal CSV solver and exact length");
for(const needle of ['self.assertEqual(len(records), 10)','for sweep in range(3):','G.close_family(state, finals, generator, C, B, L, P, A)','2 ** 80 + 1','(-0.0).hex()','test84_a_third_parse_equivalent_row_format_is_refused_at_both_boundaries','test85_duplicate_object_key_cannot_pass_an_exact_compact_preimage','test87_same_output_cap_accepts_exact_boundary_and_refuses_one_byte_less','test89_unselected_noncanonical_interior_remains_literal'])need(tests.includes(needle),"owned Python obligation "+needle);
const prior="e16d6860012284dcc5c17f120071275c4196d227a1db0c9d831567d11ebd3195",current="32ce94e3e335c396ee5c0edd98c8dd95574969296ff2d9e586f55ea1cb41972b";
need(R["history/accounting-prior.py"].split(prior).length===2&&R["history/accounting-prior.py"].replace(prior,current)===R["literal/accounting-current.py"],"Root one-token accounting pin correction");
const cfg=JSON.parse(R["reference/maintenance-config.json"]),fm=JSON.parse(R["interface/test-map.json"]),boundary=JSON.parse(R["interface/boundary.json"]);
need(cfg.commands.length===39&&cfg.commands.filter(x=>x.stage.startsWith("bind-sweep-")).length===9,"39 commands/nine family binds");
need(cfg.commands.every(x=>!JSON.stringify(x.argv).includes("maintenance_history_accounting.py")),"legacy independent writer not selected");
need(fm.file_count===8&&fm.expected_cases===90&&fm.existing_literal_cases===78&&fm.new_cases===12&&fm.actual_cases===null,"unrun eight-file90-case domain");
need(fm.command[4].includes("suite.countTestCases()==90"),"future exact90 gate");
const paths={"public_manifest_rebind_core.py":"current/core.py","test_public_manifest_rebinding.py":"current/tests.py","public_manifest_binding_cli.py":"literal/cli.py","public_generated_manifest_binding.py":"literal/generated.py","tools/maintenance_preservation_edits.py":"literal/render.py","tools/maintenance_preservation_map.py":"literal/stream.py","tools/maintenance_history_accounting.py":"literal/accounting-current.py","tools/physical_migration.py":"literal/validator.py"};
need(eq(fm.files.map(f=>f.path),Object.keys(paths)),"complete fixture path domain");
let total=0;for(const f of fm.files){need(f.mode==="100644"&&eq(f.identity,pin(R[paths[f.path]])),"fixture pin "+f.path);total+=f.identity.bytes;}
need(total===fm.total_bytes&&boundary.scope.actual_cases===null&&boundary.limits.manifest_bytes===100663296,"fixture census/source-only unchanged cap");
function legacy(row){return "    "+JSON.stringify(row,null,2).replace(/\n/g,"\n    ");}
function framed(raw){
 if(!raw.startsWith("    {\n")||!raw.endsWith("\n    }"))throw Error("Nonempty canonical record envelope");
 let quoted=false,escape=false,inner="";
 for(const c of raw.slice(6,-6)){
  if(quoted){inner+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;}
  else if(c==='"'){inner+=c;quoted=true;}
  else if(c!==" "&&c!=="\n"&&c!=="\r"&&c!=="\t")inner+=c;
 }
 if(quoted||escape)throw Error("Complete compact record string");
 const result="    {\n      "+inner+"\n    }";
 if(H.utf8(result).length>H.utf8(raw).length)throw Error("Compact record does not grow");
 return result;
}
function tokens(raw){
 const re=/"(?:\\(?:["\\/bfnrt]|u[0-9a-fA-F]{4})|[^"\\\x00-\x1f])*"|-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null|[{}\[\],:]/g;
 let cursor=0,out=[];for(const m of raw.matchAll(re)){if(!/^[\x20\t\r\n]*$/.test(raw.slice(cursor,m.index)))throw Error("Non-JSON lexical gap");out.push(m[0]);cursor=m.index+m[0].length;}
 if(!/^[\x20\t\r\n]*$/.test(raw.slice(cursor)))throw Error("Non-JSON lexical suffix");return out;
}
const samples=[{text:"two  spaces"},{text:"\t\r\n"},{text:'" quoted "'},{text:"\\ backslash \\\\"},{text:"escaped / slash"},{text:"{ } [ ] , :"},{text:"\n    }\n"},{text:"\u4e2d\u6587"},{text:"\ud83d\ude42"},{text:"\u00a0\u2028\u2029"},{array:[true,false,null,0,1,"",[],{}]},{nested:{one:{two:[{three:"four"}]}}},{same:[" repeated "," repeated "]},{order:{z:1,a:2}},{empty:""},{fraction:1.25}];
const models=[];
for(let i=0;i<samples.length;i++){
 const raw=legacy(samples[i]),out=framed(raw);
 need(eq(tokens(raw),tokens(out))&&eq(JSON.parse(raw),JSON.parse(out)),"qualified lexical/value model "+i);
 need(out.startsWith("    {\n      ")&&out.endsWith("\n    }")&&out.split("\n").length===3,"qualified stream frame "+i);
 models.push({name:"lexical-value-"+i,before:raw,after:out,qualified_java_script_model_only:true});
}
const numberRow='    {\n      "huge": 1208925819614629174706177,\n      "integer": 1,\n      "float": 1.0,\n      "negative_zero": -0.0,\n      "exponent": 1e+30\n    }';
const numberOut=framed(numberRow);need(eq(tokens(numberRow),tokens(numberOut)),"qualified exact arbitrary-size numeric lexemes");
models.push({name:"number-lexemes",before:numberRow,after:numberOut,qualified_java_script_model_only:true});
const selected={path:"fixture.txt",blob:"a".repeat(40),mode:"100644",reason:" kept  \n text "},pretty=legacy(selected),compact=framed(pretty);
for(const [name,wrong] of [["third-spacing",compact.replace("\n      ","\n       ")],["duplicate-key",compact.replace('"path":"fixture.txt",','"path":"fixture.txt","path":"fixture.txt",')]]){
 need(eq(JSON.parse(wrong),selected)&&wrong!==pretty&&wrong!==compact,"qualified exact-preimage refusal "+name);
 models.push({name,body:wrong,accepted:false,qualified_java_script_model_only:true});
}
let refused=false;try{framed('    {"path":"fixture.txt"}');}catch(e){refused=e.message==="Nonempty canonical record envelope";}
need(refused,"qualified single-line frame refusal");models.push({name:"single-line-frame",accepted:false,qualified_java_script_model_only:true});
const prefix='{\n  "retained": "literal\\n  spaces",\n  "new_files": [\n',suffix='\n  ]\n}\n';
let map=prefix+pretty+suffix;const startMap=map,proofs=[];
for(let i=0;i<10;i++){
 const old=map.slice(prefix.length,-suffix.length),nextRow=framed(legacy({...selected,reason:"selected transition "+i+"  \t"})),next=prefix+nextRow+suffix;
 need(next.slice(0,prefix.length)===map.slice(0,prefix.length)&&next.slice(-suffix.length)===map.slice(-suffix.length),"qualified untouched spans "+i);
 proofs.push({offset:prefix.length,before:old,after:nextRow});map=next;
}
for(let i=proofs.length-1;i>=0;i--){const p=proofs[i];need(map.slice(p.offset,p.offset+p.after.length)===p.after,"qualified inverse preimage "+i);map=map.slice(0,p.offset)+p.before+map.slice(p.offset+p.after.length);}
need(map===startMap,"qualified ten whole inverses");models.push({name:"ten-whole-inverses",proofs,whole_inverse_exact:true,qualified_java_script_model_only:true});
const measured=JSON.parse(R["evidence/measurement.json"]),oldBlock=R["measured/legacy2729.block"];
need(oldBlock.startsWith(",\n")&&eq(pin(oldBlock),measured.legacy_block),"whole existing2729 block");
const rows=JSON.parse("["+oldBlock.slice(2)+"]");
need(rows.length===2729&&",\n"+rows.map(legacy).join(",\n")===oldBlock,"complete legacy constructor inverse");
const rowChecks=[];
for(let i=0;i<rows.length;i++){
 const raw=legacy(rows[i]),out=framed(raw),passed=eq(tokens(raw),tokens(out))&&eq(JSON.parse(out),rows[i])&&H.utf8(out).length<=H.utf8(raw).length;
 if(!passed)throw Error("Measured row "+i);
 rowChecks.push({index:i,path:rows[i].path,passed:true});
}
const block=",\n"+rows.map(r=>framed(legacy(r))).join(",\n");
need(eq(pin(block),measured.framed_compact_block)&&measured.difference_bytes===pin(oldBlock).bytes-pin(block).bytes,"exact2729 compact measurement");
need(measured.actual_total_map_size===null&&measured.cap===100663296,"no total-map fit or cap claim");
if(mode==="compact-block")return block;
need(mode==="check","explicit check mode");
return JSON.stringify({schema:"p196.public-manifest.framed-compact-selected-rows.source-replay.v1",
status:"PASS_SOURCE_ONLY",source:pin(sourceRaw),records:S.records.map(r=>({role:r.role,identity:r.identity})),
checks,check_count:checks.length,qualified_js_models:models,qualified_js_model_count:models.length,
measured_row_checks:rowChecks,measured_row_count:rowChecks.length,measurement:measured,
whole_source_pairs:2,whole_source_spans:7,old_methods_literal:78,new_methods_required:12,
python_parse:null,python_actual_cases:null,production_selection:null,root_input:null,current_map_derivation:null,
original_endpoint_requests:0,ref_updates:[],native_acceptance:null,
qualification:"Whole source/byte correspondence and explicitly qualified JavaScript lexical/frame/inverse models only. Actual90 Python cases and the exact final guarded derive remain mandatory. No native, runtime, authority or publication acceptance."},null,2)+"\n";
};