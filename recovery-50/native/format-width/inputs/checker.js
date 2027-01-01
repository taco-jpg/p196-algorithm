return function(H,SOURCEraw,externalByRole){
const S=JSON.parse(SOURCEraw),C=[],M=[],pin=x=>H.pin(x),enc=x=>JSON.stringify(x,null,2)+"\n";
const ok=(name,v)=>{C.push({name,pass:!!v});if(!v)throw Error(name);};
const sort=v=>Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;
const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
ok("source.schema",S.schema==="p196.public-canonical-delta.lean419-width-SOURCE.v1"&&S.status==="SOURCE_ONLY_RUNTIME_RETRY_UNSELECTED");
const R={},ext=[];
for(const [role,record]of Object.entries(S.records)){
 const inline=Object.hasOwn(record,"complete_utf8");ok("record.delivery:"+role,inline!==Object.hasOwn(record,"external_role"));
 const raw=inline?record.complete_utf8:externalByRole[record.external_role];ok("record.whole:"+role,typeof raw==="string");
 ok("record.identity:"+role,eq(pin(raw),record.identity));R[role]=raw;if(!inline)ext.push(record.external_role);
}
ok("record.external-domain",eq(ext.sort(),Object.keys(externalByRole).sort()));
const inputs=Object.fromEntries(Object.entries(S.constructor_roles).map(([k,r])=>[k,R[r]]));
const out=new Function(R["builder.js"])()(H,inputs),q=r=>JSON.parse(R[r]);
for(const [k,r]of Object.entries(S.output_roles))ok("constructor.exact-output:"+k,out[k]===R[r]);
ok("constructor.full-correspondence",eq(out.correspondence,q("correspondence.json")));
const pred=q("predecessor/SOURCE.json");
for(const [key,role]of [["contract","after/canonical_delta_contract.py"],["tests","after/test_canonical_delta.py"],["driver","after/canonical_delta_verify.py"],["renderer","after/renderer.js"],["query_plan","after/type-query-plan.json"],["selection","after/selection.json"],["binding","after/binding.json"]]){
 const p=pred.records.find(x=>x.role===role);ok("predecessor.literal-current:"+key,p&&p.complete_utf8===inputs[key]&&eq(p.identity,pin(inputs[key])));
}
const official=inputs.official_format,provider=q("primary/Format-provider.json");
ok("primary.exact-commit",provider.display_url.includes("/6caaee842e9495688c1567e78c0e68dbb96942aa/")&&provider.content===official&&provider.sha===pin(official).git_blob);
ok("primary.registered-Nat-option",official.includes("register_builtin_option format.width : Nat := {")&&official.includes("pretty f (format.width.get o)"));
ok("primary.selected-Lean-commit",q("literal/old7492-input.json").lean_commit==="6caaee842e9495688c1567e78c0e68dbb96942aa");
ok("contract.exact-one-token",out.contract===inputs.contract.replace("pp.width","format.width")&&inputs.contract.split("pp.width").length===2&&out.contract.split("format.width").length===2);
ok("contract.no-native-policy-or-source-edit",out.native_source_changed===false&&out.old7492_renderer_changed===false);
const pairRoles={"registered-option":"contract","existing-case24-format-regression":"tests","driver-pin-closure":"driver","renderer-pin-and-exact-preimage-closure":"renderer"};
for(const p of out.correspondence.pairs){
 const before=inputs[pairRoles[p.label]],after=out[pairRoles[p.label]];
 let s=before;ok("pair.before:"+p.label,eq(pin(s),p.before));
 for(const [i,x]of p.spans.entries()){ok("pair.span:"+p.label+":"+i,s.slice(x.offset_utf16,x.offset_utf16+x.before.length)===x.before);s=s.slice(0,x.offset_utf16)+x.after+s.slice(x.offset_utf16+x.before.length);}
 ok("pair.forward:"+p.label,s===after&&eq(pin(s),p.after));
 for(const [i,x]of [...p.spans].reverse().entries()){ok("pair.inverse-span:"+p.label+":"+i,s.slice(x.offset_utf16,x.offset_utf16+x.after.length)===x.after);s=s.slice(0,x.offset_utf16)+x.before+s.slice(x.offset_utf16+x.after.length);}
 ok("pair.whole-inverse:"+p.label,s===before);
}
const oldPlan=JSON.parse(inputs.query_plan),newPlan=JSON.parse(out.query_plan),selection=JSON.parse(inputs.selection);
ok("query.complete33",oldPlan.records.length===33&&newPlan.records.length===33&&newPlan.modules===33&&newPlan.explicit_names===266);
let checkCount=0,axiomCount=0;
for(let i=0;i<33;i++){
 const a=oldPlan.records[i],b=newPlan.records[i],s=selection.new_sources.find(x=>x.module===a.module);
 ok("query.source-and-names:"+i,s&&a.module===b.module&&eq(a.source,b.source)&&eq(b.source,s.source)&&eq(a.public_names,b.public_names)&&eq(b.public_names,s.public_declarations));
 ok("query.exact-header:"+i,b.complete_utf8.split("\n").slice(0,4).join("\n")==="import "+b.module+"\nset_option pp.all true\nset_option pp.universes true\nset_option format.width 1000000");
 ok("query.whole-after-pin:"+i,eq(pin(b.complete_utf8),b.identity));
 ok("query.single-option-inverse:"+i,b.complete_utf8.replace("set_option format.width 1000000","set_option pp.width 1000000")===a.complete_utf8&&eq(pin(a.complete_utf8),a.identity));
 const typeLines=b.complete_utf8.split("\n").filter(x=>x.startsWith("#check @")),axiomLines=b.complete_utf8.split("\n").filter(x=>x.startsWith("#print axioms "));
 ok("query.all-type-commands-literal:"+i,eq(typeLines,a.complete_utf8.split("\n").filter(x=>x.startsWith("#check @")))&&eq(typeLines,b.public_names.map(x=>"#check @"+x)));
 ok("query.all-axiom-commands-literal:"+i,eq(axiomLines,a.complete_utf8.split("\n").filter(x=>x.startsWith("#print axioms ")))&&eq(axiomLines,b.public_names.map(x=>"#print axioms "+x)));
 checkCount+=typeLines.length;axiomCount+=axiomLines.length;
}
ok("query266-types-and266-axioms",checkCount===266&&axiomCount===266);
const inversePlan=JSON.parse(out.query_plan);inversePlan.records.forEach(x=>{x.complete_utf8=x.complete_utf8.replace("set_option format.width 1000000","set_option pp.width 1000000");x.identity=pin(x.complete_utf8);});
ok("query.whole-plan-inverse",enc(inversePlan)===inputs.query_plan);
const methodBlocks=raw=>{const starts=[...raw.matchAll(/^    def (test[0-9]+_[A-Za-z_0-9]+)\(/gm)],end=raw.indexOf("\nclass Results("),r={};starts.forEach((s,i)=>{r[s[1]]=raw.slice(s.index,i+1<starts.length?starts[i+1].index:end);});return r;};
const beforeMethods=methodBlocks(inputs.tests),afterMethods=methodBlocks(out.tests),names=Object.keys(beforeMethods);
ok("tests.exact24-names",names.length===24&&eq(names,Object.keys(afterMethods)));
for(const name of names.slice(0,23))ok("tests.literal-prior-method:"+name,beforeMethods[name]===afterMethods[name]);
const last=names[23],span=out.correspondence.pairs.find(x=>x.label==="existing-case24-format-regression").spans[1];
ok("tests.case24-only-golden-header-insertion",afterMethods[last].replace(span.after,span.before)===beforeMethods[last]);
ok("tests.case24-golden-primary-option",afterMethods[last].includes('b"set_option format.width 1000000"')&&afterMethods[last].includes('self.assertNotIn(b"set_option pp.width ",query)'));
ok("tests.owned-real-children-literal",afterMethods[last].slice(afterMethods[last].indexOf("        C.enable_reaping()"))===beforeMethods[last].slice(beforeMethods[last].indexOf("        C.enable_reaping()")));
const driverWithoutPins=raw=>raw.replace(/^PINS=.*$/m,"PINS=<EXACT_CURRENT_IDENTITIES>");
ok("driver.all-executable-definitions-literal",driverWithoutPins(inputs.driver)===driverWithoutPins(out.driver));

const oldRendered=q("before/render.json"),newRendered=JSON.parse(out.rendered),wf=q("workflow-correspondence.json");
ok("workflow.pins",eq(pin(oldRendered.workflow),wf.before)&&eq(pin(newRendered.workflow),wf.after));
let lines=oldRendered.workflow.split("\n");
ok("workflow.only-two-identity-lines",wf.changes.length===2&&eq(wf.changes.map(x=>x.index),[48,49]));
for(const x of wf.changes){ok("workflow.literal-before-line:"+x.index,lines[x.index]===x.before);lines[x.index]=x.after;}
ok("workflow.whole-forward",lines.join("\n")===newRendered.workflow);
for(const x of wf.changes)lines[x.index]=x.before;
ok("workflow.whole-inverse",lines.join("\n")===oldRendered.workflow);
ok("workflow.complete-diagnostics-literal",newRendered.workflow.slice(newRendered.workflow.indexOf("      - name: Print complete bounded selected native diagnostics"))===oldRendered.workflow.slice(oldRendered.workflow.indexOf("      - name: Print complete bounded selected native diagnostics")));
ok("workflow.exact-native-argv",wf.changes[1].before.replace(/[0-9a-f]{64}/g,"<sha>")===wf.changes[1].after.replace(/[0-9a-f]{64}/g,"<sha>"));
ok("workflow.every-bounded-run-step",newRendered.workflow.split("run: |\n").slice(1).every(x=>x.split("      - name:")[0].length<=21000));
ok("binding.whole-literal",newRendered.binding===inputs.binding&&out.selection===inputs.selection);
const actual=JSON.parse(inputs.CI_actual),fileMap=JSON.parse(out.file_map);
ok("CI.exact-current596",actual.after.commit==="36b14d098620b952949980ce72b9cb2f08e5c933"&&actual.after.files===596);
ok("CI.exact5M",fileMap.operations.length===5&&fileMap.operations.every(x=>x.operation==="M")&&new Set(fileMap.operations.map(x=>x.path)).size===5);
ok("CI.no-repository-native-source-edit",fileMap.operations.every(x=>x.path.startsWith(".github/public-p196-canonical-delta/")||x.path===".github/workflows/verify-public-p196-canonical-delta.yml"));
for(const op of fileMap.operations){const b=actual.complete_after_files[op.path];ok("CI.actual-preimage:"+op.path,b.mode===op.before.mode&&b.type===op.before.type&&b.sha===op.before.git_blob&&b.size===op.before.bytes);ok("CI.full-after:"+op.path,eq(pin(out.files[op.path]),op.identity));}
const cfg=q("literal/old7492-input.json");
for(const role of ["literal/old7492-verifier.py","literal/old7492-driver.py","pending/resume-driver-template.py","pending/resume-helper.py"])
 ok("7492.no-invalid-option:"+role,!R[role].includes("pp.width"));
ok("7492.literal-verifier-pin",eq(pin(R["literal/old7492-verifier.py"]),cfg.native_files["tools/verify.py"]));
ok("7492.literal-query-generation",R["literal/old7492-verifier.py"].includes('src = "".join(f"import {m}\\n" for m in roots) + "".join(f"#print axioms {e}\\n" for e in bes)'));
for(const a of cfg.audits){const raw=R["literal/audits/"+a.name+".lean"];ok("7492.literal-audit:"+a.name,eq(pin(raw),a.identity));ok("7492.no-invalid-audit-option:"+a.name,!raw.includes("pp.width"));}
const oldDriver=R["literal/old7492-driver.py"],pending=R["pending/resume-driver-template.py"];
for(const text of ['str(self.repo/"tools/verify.py"),"--report-json",str(report_path)','for index,audit in enumerate(self.config["audits"]):','accepted=V.accept(original,self.source,self.config,replay_rows,self.runtime)'])
 ok("7492.unchanged-native-delegation:"+text,oldDriver.includes(text)&&pending.includes(text));
const execution=q("failure/execution.json"),diag=q("failure/diagnostic-manifest.json"),stdout=R["failure/type-stdout.txt"];
ok("failure.complete-provider",execution.provider.GITHUB_RUN_ID==="53068860011"&&execution.provider.GITHUB_SHA==="36b14d098620b952949980ce72b9cb2f08e5c933");
ok("failure.wrapper-still-failed",execution.status==="FAILED_OR_INCOMPLETE"&&execution.phases.at(-1).name==="public-types-00"&&execution.phases.at(-1).status==="FAILED");
ok("failure.valid-prefix-retained",execution.phases.find(x=>x.name==="literal-changed-verifier").status==="PASSED"&&execution.phases.filter(x=>x.name.startsWith("dependency-replay-")).length===19&&execution.phases.filter(x=>x.name.startsWith("dependency-replay-")).every(x=>x.status==="PASSED"));
ok("failure.whole-stream-pin",eq(pin(stdout),diag.files["phases/048-public-types-00/stdout.log"])&&eq(pin(R["failure/execution.json"]),diag.files["execution.json"]));
ok("failure.exact-option-error",stdout.split("\n").filter(x=>x.includes("error:")).length===1&&stdout.includes("unknown option 'pp.width'"));
const model=(name,fn)=>{let pass=false,error=null;try{pass=!!fn();}catch(e){error=String(e.message);}M.push({name,pass,error,qualification:"Qualified JavaScript model; no Lean or Python runtime."});ok("model:"+name,pass);};
const refuse=f=>{try{f();return false;}catch{return true;}};
model("stale-contract-refused",()=>{const x={...inputs,contract:out.contract};return refuse(()=>new Function(R["builder.js"])()(H,x));});
model("wrong-upstream-source-refused",()=>refuse(()=>new Function(R["builder.js"])()(H,{...inputs,official_format:official+" "})));
model("wrong-current-CI-refused",()=>{const x=JSON.parse(inputs.CI_actual);x.after.commit="0".repeat(40);return refuse(()=>new Function(R["builder.js"])()(H,{...inputs,CI_actual:enc(x)}));});
model("changed-preimage-refused",()=>{const x=JSON.parse(inputs.CI_actual);x.complete_after_files[".github/public-p196-canonical-delta/canonical_delta_contract.py"].sha="0".repeat(40);return refuse(()=>new Function(R["builder.js"])()(H,{...inputs,CI_actual:enc(x)}));});
model("same24-method-domain",()=>eq(names,Object.keys(afterMethods)));
model("old-option-not-generated",()=>newPlan.records.every(x=>!x.complete_utf8.includes("pp.width")));
model("all266-query-pairs-retained",()=>newPlan.records.reduce((s,x)=>s+x.public_names.length,0)===266);
return {schema:"p196.public-canonical-delta.lean419-width-result.v1",status:"PASS_SOURCE_ONLY",SOURCE:pin(SOURCEraw),
 record_count:Object.keys(R).length,conditions:C,condition_count:C.length,qualified_models:M,qualified_model_count:M.length,
 controls:{contract:pin(out.contract),tests:pin(out.tests),driver:pin(out.driver),renderer:pin(out.renderer),query_plan:pin(out.query_plan),render:pin(out.rendered),file_map:pin(out.file_map)},
 exact_control_pairs:4,exact_control_spans:10,exact_query_pairs:33,unchanged_type_queries:266,unchanged_axiom_queries:266,case_domain:24,
 CI_delta:{A:0,M:5,D:0,files:596,other_literal:591},source_snapshot:"dd8dbfe9967aa7b6c060c7c77903024377fa54bc",
 old7492_sources_and_renderers:"UNCHANGED_NO_BAD_OPTION_FOUND",diagnostics:"WHOLE_LITERAL",prior_execution:"FAILED_OR_INCOMPLETE_VALID_NATIVE_PREFIX_RETAINED_SEPARATELY",
 actual_Python_cases:null,actual_new52_native:null,Root_acceptance:null,original_endpoint_requests:0,ref_updates:0};
};