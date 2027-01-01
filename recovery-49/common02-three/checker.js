return function(H,sourceRaw,mode="check"){
const S=JSON.parse(sourceRaw),checks=[],models=[],ok=(v,k)=>{checks.push({label:k,pass:!!v});if(!v)throw Error(k)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),enc=v=>JSON.stringify(v,null,2)+"\n",R={};
ok(S.schema==="p196.common02.compatibility-SOURCE.v1"&&S.status==="SOURCE_ONLY_NATIVE_PENDING","SOURCE_SCOPE");ok(S.records.length===S.record_count,"RECORD_CENSUS");
for(const row of S.records){ok(typeof row.complete_utf8==="string"&&!Object.hasOwn(R,row.role)&&eq(H.pin(row.complete_utf8),row.pin),"WHOLE_RECORD:"+row.role);R[row.role]=row.complete_utf8;}
const P=JSON.parse(R["pairs.json"]),A=JSON.parse(R["projection.json"]),D=JSON.parse(R["providers.json"]),header=new Function(R["helpers/text-headers.js"])(),T=new Function(R["helpers/raw-tree.js"])();
const expected=[
["P196.Nondecimal.GeneralBase.IntrinsicCarries.IntrinsicCarry","78864c0a74b3696d0af9e2db6e0362e0de458c3c",[["","have _ := hb; "],["xs","_"]]],
["P196.DigitCarry.FiniteProducts.MarkerCounts.NumericMarkerCount","6ac0dce1e511b52e79b7551ff1f14af156ccf9b0",[["","  have _ := hL\n"]]],
["P196.Periodic.Bulk.BulkArithmetic.Scalar","44deb90fdb78296a3589dc58ebbaffb89f37b2ab",[["","  have _ := hb\n"],["","  have _ := hb\n"]]]
];
ok(P.pairs.length===3&&same(P.base,{commit:"9d2ea7767e50b3f4494d81e620ed6aeb817bf767",tree:"b10ffcbab8ee555e9290c5d72f2ccc442722d888",lean_tree:"029e3ef7c974ed364520afa92b00bc7d40877398",files:112010}),"EXACT_SELECTED_BASE");
let decls=0,spans=0,queries=0;
function pairCheck(p,e){
 ok(p.module===e[0]&&p.path==="lean/"+p.module.replaceAll(".","/")+".lean"&&p.before.git_blob===e[1],"EXACT_PATH_ORIGINAL_OWNER");
 ok(eq(H.pin(p.before_complete_utf8),p.before)&&eq(H.pin(p.after_complete_utf8),p.after),"WHOLE_SOURCE_PAIR");
 ok(same(p.spans.map(x=>[x.before,x.after]),e[2]),"EXACT_COMPATIBILITY_SPAN_DOMAIN");
 let f=p.before_complete_utf8,g=p.after_complete_utf8;
 for(const s of p.spans.slice().reverse()){ok(f.slice(s.before_offset,s.before_offset+s.before.length)===s.before&&g.slice(s.after_offset,s.after_offset+s.after.length)===s.after,"EXACT_SOURCE_SPAN");f=f.slice(0,s.before_offset)+s.after+f.slice(s.before_offset+s.before.length);g=g.slice(0,s.after_offset)+s.before+g.slice(s.after_offset+s.after.length);}
 ok(f===p.after_complete_utf8&&g===p.before_complete_utf8,"COMPLETE_SOURCE_FORWARD_INVERSE");
 const a=header(p.before_complete_utf8),b=header(p.after_complete_utf8);ok(same(a,b)&&same(a,p.public_headers_imports_options_namespaces),"PUBLIC_WRITTEN_HEADERS_BINDERS_IMPORTS_OPTIONS_NAMESPACES_LITERAL");
 for(const d of a.declarations)ok(b.declarations.find(x=>x.name===d.name)?.header===d.header,"LITERAL_HEADER:"+p.module+":"+d.name);
 const lines=x=>x.split("\n").filter(l=>l.startsWith("#print axioms "));ok(same(lines(p.before_complete_utf8),lines(p.after_complete_utf8)),"AXIOM_QUERY_LINES_LITERAL");
 for(const s of p.spans)ok(!/\b(?:set_option|sorry|admit|native_decide|cast|axiom)\b/.test(s.after),"NO_SUPPRESSION_NEW_AXIOM_OR_BYPASS");
 return{declarations:a.declarations.length,queries:lines(p.after_complete_utf8).length};
}
for(let i=0;i<P.pairs.length;i++){const p=P.pairs[i],counts=pairCheck(p,expected[i]);decls+=counts.declarations;queries+=counts.queries;spans+=p.spans.length;ok(eq(H.pin(R["after/"+p.module+".lean"]),p.after),"CURRENT_HOSTED_AFTER");}
ok(decls===54&&spans===5,"EXACT_54_HEADERS_FIVE_EDITS");
const projection=new Function(R["builder.js"])()(H,T,R["pairs.json"],R["providers.json"],R["fresh-commit.json"]);ok(projection===R["projection.json"],"EXACT_NATIVE_PROJECTION_CONSTRUCTION");
ok(A.operations.length===3&&A.operations.every(x=>x.operation==="M"&&x.before!==null&&Object.keys(x.before).sort().join(",")==="bytes,git_blob,mode,type"&&Object.keys(x.after).sort().join(",")==="bytes,git_blob,mode,type"),"THREE_FOUR_KEY_M_TUPLES");
const after=new Map(),before=new Map();let entries=0;
for(const d of A.complete_changed_directories){ok(T(H,d.before_entries).sha===d.before_tree&&T(H,d.after_entries).sha===d.after_tree,"WHOLE_NATIVE_TREE_HASH");ok(d.before_entries.length===d.after_entries.length,"DIRECTORY_DOMAIN");
 for(const e of d.before_entries){entries++;const a=d.after_entries.find(x=>x.path===e.path),full=d.path?d.path+"/"+e.path:e.path,p=P.pairs.find(x=>x.path===full);ok(a&&a.mode===e.mode&&a.type===e.type,"UNCHANGED_PATH_MODE_TYPE");if(p)ok(e.sha===p.before.git_blob&&a.sha===p.after.git_blob&&e.size===p.before.bytes&&a.size===p.after.bytes,"EXACT_REPAIR_LEAF");else if(e.type==="tree"&&after.has(full))ok(a.sha===after.get(full)&&e.sha===before.get(full),"COMPLETE_CHILD_JOIN");else ok(same(a,e),"EVERY_UNSELECTED_ENTRY_LITERAL");}
 after.set(d.path,d.after_tree);before.set(d.path,d.before_tree);}
ok(after.size===12&&after.get("")===A.target.tree&&after.get("lean")===A.target.lean_tree&&before.get("")===P.base.tree&&before.get("lean")===P.base.lean_tree,"COMPLETE_BIDIRECTIONAL_ROOT_JOIN");
ok(A.target.tree==="12ce4494a69431bad71130bae1f247cc29a03333"&&A.target.lean_tree==="ab7c48718cdbd80427dcf9e2b78bfbb04e3aba63"&&A.target.files===112010&&A.target.commit===null,"COMPUTED_UNSELECTED_TARGET");
const execution=JSON.parse(R["execution.json"]),receipt=JSON.parse(R["receipt.json"]),phase=execution.phases.find(x=>x.name==="public-shared-compile");
ok(execution.provider.GITHUB_RUN_ID==="53044941937"&&execution.provider.GITHUB_JOB==="common02"&&execution.provider.GITHUB_SHA==="3d255f82955180326c7e841e6c73c15055c1440b"&&execution.status==="FAILED_OR_INCOMPLETE","EXACT_FAILED_ORIGINAL_PROVIDER");
ok(execution.snapshot.lean_tree===P.base.lean_tree&&eq(phase.identity,H.pin(R["receipt.json"]))&&phase.status==="FAILED","FAILED_PHASE_WHOLE_JOIN");
ok(receipt.status==="FAILED"&&receipt.returncode===1&&receipt.complete_streams===true&&receipt.overflow===false&&receipt.interrupted_signal===null,"COMPLETE_FAILED_COMPILER_RECEIPT");
ok(eq(receipt.streams.stdout,H.pin(R["stdout.log"])),"WHOLE_ORIGINAL_STDOUT");
const errors=R["stdout.log"].split("\n").filter(x=>/^error: .*\.lean:[0-9]+:[0-9]+:/.test(x));
ok(errors.length===5&&errors.every(x=>x.includes("unused variable")),"EXACT_FIVE_SOURCE_DIAGNOSTICS");
const expectedErrors=[["IntrinsicCarry.lean:10:33","hb"],["IntrinsicCarry.lean:70:11","xs"],["NumericMarkerCount.lean:49:44","hL"],["Scalar.lean:44:31","hb"],["Scalar.lean:61:34","hb"]];
for(let i=0;i<errors.length;i++)ok(errors[i].includes(expectedErrors[i][0])&&errors[i].endsWith("unused variable \u0060"+expectedErrors[i][1]+"\u0060"),"EXACT_DIAGNOSTIC:"+i);
const failed=R["stdout.log"].split("Some required builds logged failures:\n");ok(failed.length===2&&same(failed[1].trim().split("\n").map(x=>x.slice(2)),expected.map(x=>x[0])),"EXACT_THREE_FAILED_MODULES");
const selected52=JSON.parse(R["current52-selection.json"]),domain52=[...selected52.new_sources,...selected52.current_dependencies].map(x=>x.module);
ok(selected52.new_sources.length===33&&selected52.current_dependencies.length===19&&P.pairs.every(x=>!domain52.includes(x.module)),"DISJOINT_FROM_SEALED_COMPLETE_52_SOURCE_CLOSURE");
function refuse(name,mutate){const p=JSON.parse(JSON.stringify(P.pairs[0]));mutate(p);const start=checks.length;let error=null;try{pairCheck(p,expected[0]);}catch(e){error=String(e);}const observed=checks.splice(start);ok(error!==null,"QUALIFIED_NEGATIVE:"+name);models.push({name,refused:true,expected_failure:error,observed_source_steps:observed,scope:"JavaScript source refusal model; no Lean execution."});}
refuse("extra proof command",p=>{p.after_complete_utf8+="\n";p.after=H.pin(p.after_complete_utf8);});
refuse("public binder renamed",p=>{p.after_complete_utf8=p.after_complete_utf8.replace("(hb : 2 ≤ b)","(_hb : 2 ≤ b)");p.after=H.pin(p.after_complete_utf8);});
refuse("warning suppression instead of repair",p=>{p.spans[0].after="set_option linter.unusedVariables false\n";});
refuse("wrong selected source owner",p=>p.before.git_blob="0".repeat(40));
ok(mode==="check","EXACT_MODE");
return enc({schema:"p196.common02.compatibility-source-result.v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",record_count:S.records.length,source_conditions:checks.length,all_conditions_pass:checks.every(x=>x.pass),qualified_refusal_models:models,complete_pairs:3,exact_spans:5,public_written_declarations:decls,source_axiom_queries:queries,complete_native_directories:12,complete_native_entries:entries,computed_target:A.target,failed_original:{run:"53044941937",job:"common02",status:"FAILED_OR_INCOMPLETE",whole_stdout:H.pin(R["stdout.log"]),source_errors:errors,failed_modules:expected.map(x=>x[0])},current52_source_closure_disjoint:true,native_execution_here:0,original_endpoint_requests_here:0,ref_updates_here:0,actual_compiler_result:null,official_replay:null,qualification:"Whole source/header/import/inverse and native-directory projection checks only. Lake log labels are not official object replay. The entire failed common02 product universe remains inadmissible; any valid417 prefix must pass a separate explicit compilation-only cross-run admission."});
};