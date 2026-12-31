return function(H,sourceRaw,priorRaw,bodies,aux){
"use strict";
const checks=[];function need(ok,name,detail=null){checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);}
function pin(raw,p,name){need(typeof raw==="string",name+":whole-text");const q=H.pin(raw);for(const f of ["bytes","sha256","git_blob"])need(q[f]===p[f],name+":"+f);return q}
function testBlocks(raw){const lines=raw.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^    def (test\w*)\(/.exec(lines[i]);if(!m)continue;let j=i+1;for(;j<lines.length;j++){const t=lines[j];if(t.trim()&&(!t.startsWith("    ")||/^    (def |class |@)/.test(t)))break;}const body=lines.slice(i,j).join("\n").replace(/\n+$/,"");if(Object.hasOwn(out,m[1]))throw Error("Duplicate fixture "+m[1]);out[m[1]]=body;}return out;}
function includes(raw,text,name){need(raw.includes(text),name);}
const S=JSON.parse(sourceRaw),P=JSON.parse(priorRaw);
pin(sourceRaw,{bytes:50271,sha256:"b896e1fdfa0c2185e5e08ca10f0de1d4f251e58d07015c5d57dcbf81cd31fd0b",git_blob:"d9e292a0004cc9ef707a0c3557968425c89894b2"},"current-source");
pin(priorRaw,S.supersedes,"complete-prior-source");
need(S.schema==="p196.reviewed-baseline-relocation-controls.v2","source-schema");
need(S.status==="SOURCE_REVIEW_ONLY_UPDATED_RUNTIME_PENDING","source-only-status");
need(S.rows.length===9&&new Set(S.rows.map(x=>x.role)).size===9,"nine-exact-pairs");
const pairs=[],methods=[];
for(const r of S.rows){
 const b=bodies[r.role];need(!!b,r.role+":present");pin(b.before,r.before,r.role+":before");pin(b.after,r.after,r.role+":after");
 let work=b.before;const traces=[];
 r.exact_spans.forEach((s,i)=>{need(typeof s.before==="string"&&s.before.length>0&&typeof s.after==="string",r.role+":span-shape:"+i);const count=work.split(s.before).length-1;need(count===1,r.role+":unique-span:"+i,count);const offset=work.indexOf(s.before);work=work.slice(0,offset)+s.after+work.slice(offset+s.before.length);traces.push({index:i,offset,before:H.pin(s.before),after:H.pin(s.after)});});
 need(work===b.after,r.role+":whole-forward");
 for(let i=r.exact_spans.length-1;i>=0;i--){const s=r.exact_spans[i],t=traces[i];need(work.slice(t.offset,t.offset+s.after.length)===s.after,r.role+":inverse-span:"+i);work=work.slice(0,t.offset)+s.before+work.slice(t.offset+s.after.length);}
 need(work===b.before,r.role+":whole-inverse");pairs.push({role:r.role,before:r.before,after:r.after,spans:traces});
 if(/tests-after$/.test(r.role)){const old=testBlocks(b.before),cur=testBlocks(b.after);for(const[n,text]of Object.entries(old))need(cur[n]===text,r.role+":literal-old-method:"+n);methods.push({role:r.role,old:Object.keys(old).length,current:Object.keys(cur).length,added:Object.keys(cur).filter(n=>!Object.hasOwn(old,n))});}
 const prior=P.rows.find(x=>x.role===r.role);if(prior){need(JSON.stringify(r.before)===JSON.stringify(prior.before),r.role+":same-original");if(r.superseded_after){need(JSON.stringify(r.superseded_after)===JSON.stringify(prior.after),r.role+":prior-after-pin");pin(b.prior_after,r.superseded_after,r.role+":complete-superseded-after");}else need(JSON.stringify(r.after)===JSON.stringify(prior.after),r.role+":unchanged-after");}
}
const core=bodies["binding-core-after"].after,phy=bodies["physical-migration-after"].after,tests=bodies["binding-tests-after"].after,pt=bodies["physical-tests-after"].after,refs=bodies["reference-support-after"].after,cat=bodies["archive-catalog-after"].after,account=bodies["history-accounting-after"].after;
const bm=methods.find(x=>x.role==="binding-tests-after");need(bm.old===62&&bm.current===74&&bm.added.length===12,"62-literal-plus12-binding-fixtures");
need(methods.find(x=>x.role==="physical-tests-after").added.length===9,"nine-new-physical-fixtures");
need(methods.find(x=>x.role==="cp431-tests-after").added.length===1,"one-new-CP431-fixture");
need(methods.find(x=>x.role==="migration-reference-tests-after").added.length===3,"three-new-reference-fixtures");
for(const [needle,label] of [
['type(entry.get("bytes")) is int',"tuple-int-without-bool"],['typed_tree({source: op.get("before")})',"request-before-strict-tuple"],['typed_tree({destination: op.get("after")})',"request-after-strict-tuple"],
['need(old in baseline, "Reviewed relocation original owner absent")',"existing-original-owner"],
['need(key not in reviewed, "Duplicate reviewed baseline relocation")',"duplicate-approval-refusal"],
['request["original_path"] == old and request["relocation"] == op',"exact-approval-operation-join"],
['need(op["path"] not in v["additions"],',"existing-addition-refusal"],
['need(key not in reviewed, "Reviewed relocation does not own a baseline source")',"unowned-source-refusal"],
['need(consumed == set(reviewed), "Unmatched reviewed baseline relocation request")',"complete-approval-consumption"],
['and op["destination"] not in v["additions"],',"destination-ownership-refusal"],
['prior_history[-1].get("new_path") == previous',"prior-history-chain"],
['copy.deepcopy(prior_history) + copy.deepcopy(baseline_history[old])',"literal-prior-history"],
['need(len(baseline) + counts["new_files"] + 1 == len(current),',"complete-file-accounting"],
['"public_validator_result": None, "map_written": False',"no-invented-runtime"],
['MAX_MANIFEST_BYTES = 100663296',"unchanged96MiB-cap"]])includes(core,needle,label);
need(core.indexOf('typed_tree({source: op.get("before")})')<core.indexOf('reviewed[key] = request'),"typed-before-admission");
includes(tests,'for side in ("before", "after"):',"both-tuple-regression");
includes(tests,'for value in (5.0, True):',"float-bool-regression");
includes(tests,'self.assertEqual(op[side]["bytes"], 5)',"equal-float-counterexample-size");
includes(tests,'self.assertRaisesRegex(ValueError, "Unsupported tree tuple")',"typed-failure-regression");
for(const [needle,label]of[
['isinstance(step[field], str) and _BLOB.fullmatch(step[field])',"history-strict-identity"],
['type(step["bytes"]) is not int',"history-int-without-bool"],
['raise ValueError("Disconnected relocation history: " + destination)',"history-continuity"],
['raise ValueError("Cyclic or repeated relocation history: " + destination)',"history-cycle-refusal"],
['if previous != destination:',"history-reaches-current"],
['self._alias_owners[old] = owner',"retained-owner"],
['raise ValueError("Historical alias collides with a baseline owner: " + name)',"alias-read-before-baseline-refusal"],
['errors.append("Relocated source remains at its historical path: " + alias)',"duplicate-old-path-refusal"]])includes(phy,needle,label);
includes(pt,'step[field] = int("1" * 40)',"numeric40-identity-counterexample");
for(const f of ["numeric-blob","numeric-source-commit","numeric-target-commit"])includes(pt,f,"numeric-case:"+f);
includes(refs,'relocation_aliases = migration.path_aliases()',"validated-alias-consumer");
includes(refs,'current = moves.get(prior_path) or relocation_aliases.get(prior_path)',"literal-fallback");
includes(refs,'and kind == "source-path" and live_repo_path is None):',"no-clickable-link-waiver");
const specific=cat.indexOf('"research/checkpoints/494839-source-progress-cp431/root61_eleven_fifteen"'),general=cat.indexOf('"research/checkpoints/494839-source-progress-cp431":');
need(specific>=0&&specific<general,"CP431-specific-before-general");
includes(cat,"require(not (mapped != name and name in paths and mapped in paths),","CP431-ambiguity-refusal");
const oldCat=bodies["archive-catalog-after"].before;need(cat.slice(cat.indexOf("def current_path("))===oldCat.slice(oldCat.indexOf("def current_path(")),"archive-all-functions-literal");
const accRow=S.rows.find(r=>r.role==="history-accounting-after");need(accRow.exact_spans.length===2,"accounting-only-two-pin-spans");
pin(aux.catalog,{bytes:114164,sha256:"e16d6860012284dcc5c17f120071275c4196d227a1db0c9d831567d11ebd3195",git_blob:"2bcf746737808ec25bf8e12cb966306a80c33221"},"whole-current-catalog");
includes(account,H.pin(aux.catalog).sha256,"accounting-catalog-exact");
includes(account,H.pin(phy).sha256,"accounting-current-resolver-exact");
pin(aux.finding,{bytes:3078,sha256:"f6ec34630743a591bac7c2b83c7aae262cee7d7c0afde25e57624cc95257b370",git_blob:"86c6a277e161ea156b745b68f1137b6a34a61167"},"original-independent-findings");
pin(aux.failure,S.observed_catalog_binding_failure,"original-full-suite-failure");
const F=JSON.parse(aux.failure);pin(aux.stderr,F.stderr,"complete-original-failure-stderr");
need(F.tests_run===1213&&F.errors===17&&F.failures===2,"original-failure-counts-literal");
need(aux.stderr.split("ValueError: Reviewed accounting dependency changed: tools/research_catalog.py").length-1===17,"17-exact-dependency-errors");
includes(aux.stderr,"Ran 1213 tests in 48.430s","full-suite-domain");
includes(aux.stderr,"FAILED (failures=2, errors=17)","failed-result-retained");
need(S.scope.total_binding_methods===74&&S.scope.total_isolated_cases_expected===113,"updated-actual-case-debt");
need(S.scope.native_acceptance===false&&S.scope.mathematical_source_changes===false&&S.scope.actual_complete_repository_tests_required===true,"scope-boundaries");
const models=[];
function model(name,fn,expected){let observed;try{observed=fn()}catch(e){observed="REFUSE"}need(observed===expected,"qualified-model:"+name);models.push({name,observed,qualification:"Typed predicate model in JavaScript, not Python execution."});}
const size=tag=>{if(tag.kind!=="int"||tag.value<0)throw Error("size");return"PASS"};
for(const tag of [{kind:"int",value:0},{kind:"int",value:5},{kind:"float",value:5},{kind:"bool",value:true},{kind:"int",value:-1}])model("tuple-size:"+tag.kind+":"+tag.value,()=>size(tag),tag.kind==="int"&&tag.value>=0?"PASS":"REFUSE");
const identity=x=>{if(typeof x!=="string"||!/^[0-9a-f]{40}$/.test(x))throw Error("identity");return"PASS"};
for(const [name,x,want]of[["valid","1".repeat(40),"PASS"],["integer",BigInt("1".repeat(40)),"REFUSE"],["uppercase","A".repeat(40),"REFUSE"],["short","a".repeat(39),"REFUSE"],["null",null,"REFUSE"]])model("history-identity:"+name,()=>identity(x),want);
return {schema:"p196.baseline84.independent-replay.v1",status:"PASS_SOURCE_ONLY_EXACT_CORRECTED_CONTROLS",SOURCE:H.pin(sourceRaw),predecessor:H.pin(priorRaw),conditions:checks.length,qualified_models:models.length,pairs,method_domains:methods,checks,models,Python_execution:null,current113_execution:null,complete_repository_execution:null,native_acceptance:false,physical_or_map_installation:false,qualification:"Complete source-pair/inverse and typed-source review. Prior112 success and original1213 failure retain their own immutable source scopes. Source block scanning trims only separating trailing newlines; it is not a Python parser."};
}