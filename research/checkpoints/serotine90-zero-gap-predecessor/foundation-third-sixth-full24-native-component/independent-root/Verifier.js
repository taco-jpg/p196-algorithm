function independentlyReviewFoundationFull24(input,U){
"use strict";
const checks=[];const ok=(n,v)=>{if(!v)throw Error("Independent Full24: "+n);checks.push({name:n,pass:true});};
const norm=r=>({bytes:r.bytes,git_blob:r.git_blob??r.computed_git_blob,sha256:r.sha256});
const id=raw=>norm(U.rawIdentity(U.utf8Encode(raw)));
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
const auth=(r,n)=>{ok(n+" complete body",r&&typeof r.raw==="string");ok(n+" whole bytes",eq(id(r.raw),norm(r.record)));return r.raw;};
ok("Independent review input",input.schema==="p196-root179-independent-foundation-full24-input-v1");
const a=JSON.parse(auth(input.author_input,"Author complete source input"));
const idx=JSON.parse(auth(input.author_index,"Author index"));
const checks529=JSON.parse(auth(input.author_checks,"Saved author529 result"));
ok("Author529 exact saved reproduction",input.author529_reproduction_exact===true&&checks529.passed===529&&input.author529_reproductions===1);
ok("No historical source suite rerun",input.old_source_suites_reexecuted===0);
const files=a.files;
for(const [path,row]of Object.entries(files))auth(row,"Runtime "+path);
for(const [path,row]of Object.entries(a.metadata))auth(row,"Metadata "+path);
const s=JSON.parse(files["scope.json"].raw),c=files["third_sixth_full24.py"].raw,b=JSON.parse(files["run-binding.inactive.json"].raw);
const contract=JSON.parse(a.metadata["Contract.json"].raw),api=JSON.parse(a.metadata["API.json"].raw),types=JSON.parse(a.metadata["FullTypes.json"].raw);
const target="P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction",endpoint=target+".third_sixth_history_impossible";
ok("Exactly Foundation-only one target",s.targets.length===1&&s.targets[0].module===target&&s.infrastructure.length===0);
const t=s.targets[0],p=t.full_statements[0],src=files[t.source.path].raw,audit=files[t.audit.path].raw;
ok("Pinned source and full audit",t.source.git_blob==="e8ce32de39cc2be83fc6b2aee7b1b8cb44fce645"&&t.audit.git_blob==="a5e3ce7fd060a1c1b2ef0d94e728ec7b52899591");
ok("Exact one public endpoint",eq(t.endpoints,[endpoint])&&t.full_statements.length===1&&t.supplemental_statements.length===0&&p.endpoint===endpoint);
const names=["x","w","v","s","P","Q","hx","hw","hv","hs","hroom","hwidth","hxg","hwng","hvng","hsng","hxw","hwv","hvs","hsm5","hwp","hvp","hsp","hxlast"];
ok("Complete24 names and literal call",eq(p.argument_names,names)&&p.explicit_arguments===24&&p.full_call.replace(/\s+/g," ")==="exact "+endpoint+" "+names.join(" "));
ok("Whole source header and audit statement literal",src.split(p.public_header+" := by").length===2&&audit.split(p.full_block).length===2&&p.full_header===p.public_header.replace("theorem third_sixth_history_impossible","example"));
ok("Unweakened False result",p.complete_public_result==="False"&&p.public_header.endsWith(": False")&&types.complete_public_result==="False");
ok("Foundation dependency only",eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"])&&eq(t.imports,["P196.Foundations.LychrelDigitSums"]));
ok("Audit imports selected module only",eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[target]));
ok("One source and imported axiom query",eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),["third_sixth_history_impossible"])&&eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),[endpoint]));
ok("No forbidden proof escapes",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|implemented_by|extern/.test(src+"\n"+audit));
const guards=["(hx : Admissible P x)","(hw : Admissible Q w)","(hv : Admissible Q v)","(hs : Admissible Q s)","(hroom : 6 < P)","(hwidth : Q = P + 1)","(hxg : carry x P = 1)","(hwng : carry w Q = 0)","(hvng : carry v Q = 0)","(hsng : carry s Q = 0)","(hxw : ∀ i, i < P → nextColumns x P i = w i)","(hwv : ∀ i, i < Q → nextColumns w Q i = v i)","(hvs : ∀ i, i < Q → nextColumns v Q i = s i)","(hsm5 : nextColumns s Q 5 = 6)","[1,6,8,5,6,13]","[2,12,16,10,13,6]","[5,5,14,2,7,13]","(hxlast : x 5 = 18 ∨ (x 4 = 4 ∧ x 5 = 9))"];
for(const g of guards)ok("Retained premise "+g,p.public_header.includes(g));
ok("Same-column contradiction retained",src.includes(") : w 6 ≤ 1 := by")&&src.includes("8 ≤ nextColumns x P 6 := by")&&src.includes("have hJoin := hxw 6 hroom\n  omega"));
ok("Finite carry recurrence used",src.includes("have hW := thirteen_six_cut w Q")&&src.includes("have hV := six_thirteen_cut v Q")&&src.includes("have hS := thirteen_six_cut s Q")&&src.includes("have hSmall := three_row_seventh_small w v s Q")&&src.includes("have hLarge := growing_last_large x P"));
ok("Scope counts1/1/24/3",s.counts.fresh_modules===1&&s.counts.new_full_endpoints===1&&s.counts.explicit_arguments===24&&s.counts.native_stages===3&&s.counts.full_audit_examples===1);
ok("Restoration25/60 to initial25/62 final26/63",s.counts.retained_parent_objects===25&&s.counts.retained_parent_context_files===60&&s.counts.initial_context_files===62&&s.counts.final_context_objects===26&&s.counts.final_context_files===63);
ok("No old native runs or ledger writes",s.counts.accepted_dependency_compiles===0&&s.counts.accepted_dependency_replays===0&&s.counts.infrastructure_compiles===0&&s.counts.canonical_ledger_entries_added===0);
ok("Group caps1200 with zero prior",eq(s.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(s.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
ok("Bounded memory/process/audit",s.limits.virtual_memory_bytes===8589934592&&s.limits.one_cpu===true&&s.limits.threads===1&&s.limits.per_audit_wall_seconds===60);
ok("Measured group clamp uses both inherited remaining values",c.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&c.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&c.includes('require(wall > 0, "Full24 cumulative wall budget exhausted")')&&c.includes('require(cpu >= 1, "Full24 cumulative CPU budget exhausted")'));
ok("Scope/controller/inactive hash closure",eq(JSON.parse(c.match(/^SPEC = (.+)$/m)[1]),norm(files["scope.json"].record))&&eq(b.scope_record,norm(files["scope.json"].record))&&eq(b.controller_record,norm(files["third_sixth_full24.py"].record)));
for(const k of["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"])ok("Future binding NULL "+k,b[k]===null);
ok("Inactive and no provider acquisition",b.state.startsWith("INACTIVE_SOURCE_ONLY_")&&s.provider_requests_by_component===0&&!/\burllib\b|\brequests\.|download_workflow_artifact|api\.github\.com/.test(c));
ok("One three-kind native loop",c.split('for kind in ("compile", "replay", "audit"):').length===2&&c.split('self.stage(number, kind, row, "NEW_SOURCE")').length===2);
ok("Axiom equality before object acceptance",c.indexOf('require(observations["compile"] == observations["audit"]')<c.indexOf('self.accepted[row["module"]] ='));
ok("Original compiler before and after",c.includes('self.observed_compiler("before-native")')&&c.includes('self.observed_compiler("after-native")'));
ok("Protected full context and exact stages before acceptance",c.includes('len(self.accepted) == 1 and len(self.objects) == 26 and len(final) == 63')&&c.includes('len(self.stage_records) == 3 and all(r["status"] == "PASS" for r in self.stage_records)')&&c.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
ok("Export and budget gate before status",c.includes('require(not self.export_errors and not self.raw_exporter.missing_members,')&&c.includes('self.remaining()\n        self.status = "THIRD_SIXTH_ONE_MODULE_ONE_FULL_ENDPOINT24_ACCEPTED"'));
ok("Partial object never full acceptance",c.includes('"partial_object_presence_is_not_acceptance": True')&&c.includes('"FAILED_NO_FULL_THIRD_SIXTH_FULL24_ACCEPTANCE"'));
const members=[];for(const n of["compiler-before-native","compiler-after-native"]){for(const x of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+x);members.push(n+".json");}
for(const n of["01-compile","02-replay","03-audit"]){for(const x of["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+n+"/"+x);members.push("stage-inputs/"+n+".json","stage-results/"+n+".json");}
members.push("third-sixth-full24-parent-validation.json","third-sixth-full24-acceptance.json","attempt-result.json");
ok("Independently constructed complete31 export set",members.length===31&&new Set(members).size===31&&eq(members,contract.output.raw_success_members));
ok("Host current-bindings explicitly deferred",contract.output.host_binding_originals_required_for_later_actual_review===2&&contract.output.host_binding_export_not_implemented_here===true&&contract.current_carrier===null&&contract.current_execution===null);
const inv=JSON.parse(auth(a.inverse,"Complete inverse"));
ok("Thirteen exact inverse paths",eq(inv.pairs.map(p=>p.path).sort(),[...Object.keys(files),...Object.keys(a.metadata)].sort()));
for(let j=0;j<inv.pool.length;j++)ok("Pool whole body "+j,eq(id(inv.pool[j].body),norm(inv.pool[j].record)));
let stageN=0,editN=0;
function splice(raw,edits){let cursor=0,out="";for(const e of edits){if(!Number.isInteger(e.offset)||e.offset<cursor||raw.slice(e.offset,e.offset+e.old_text.length)!==e.old_text)throw Error("Invalid independent edit span");out+=raw.slice(cursor,e.offset)+e.new_text;cursor=e.offset+e.old_text.length;}return out+raw.slice(cursor);}
for(const pair of inv.pairs){let raw=inv.pool[pair.before_ref].body;ok("Pair initial whole identity "+pair.path,eq(id(raw),norm(pair.before_record)));for(const stage of pair.stages){stageN++;editN+=stage.edits.length;if(raw!==inv.pool[stage.before_ref].body)throw Error("Unlinked inverse stage");const next=splice(raw,stage.edits);if(next!==inv.pool[stage.after_ref].body)throw Error("Forward inverse mismatch");let shift=0;const edits=stage.edits.map(e=>{const v={offset:e.offset+shift,old_text:e.new_text,new_text:e.old_text};shift+=e.new_text.length-e.old_text.length;return v;});if(splice(next,edits)!==raw)throw Error("Backward inverse mismatch");raw=next;}ok("Pair bidirectional complete result "+pair.path,raw===(files[pair.path]??a.metadata[pair.path]).raw&&eq(id(raw),norm(pair.after_record)));}
ok("Exact full inverse counts",stageN===43&&editN===59&&inv.pool.length===47&&inv.pairs.length===13);
for(const path of[t.source.path,t.audit.path,"helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"]){const pair=inv.pairs.find(p=>p.path===path);ok("Proof/audit/helper literal copy "+path,pair.before_ref===pair.after_ref&&pair.origin.kind==="LITERAL_COPY");}
const old=a.baseline.files["k1_foundation_pair.py"].raw;
ok("Complete carrier restoration baseline reused literally",c.slice(c.indexOf("class CompactInput:"),c.indexOf("class ThirdSixthFull24("))===old.slice(old.indexOf("class CompactInput:"),old.indexOf("class KOneFoundationPair(")));
for(const path of["helpers/standalone_gate.py","helpers/export_stage_bytes.py","helpers/exact_r95.py"])ok("Exact inherited helper bytes "+path,files[path].raw===a.baseline.files[path].raw);
ok("Only source review; execution and outputs NULL",a.current_carrier===null&&a.current_execution===null&&a.current_native_outputs===null&&a.current_admission===null&&idx.current_execution===null&&idx.current_native_admission===null);
return{schema:"p196-root179-independent-foundation-full24-checks-v1",status:"PASS_SOURCE_COMPONENT_NATIVE_PENDING",passed:checks.length,checks,selected:idx.selected,scope:{modules:1,endpoints:1,explicit_arguments:24,stages:3,parent_objects:25,parent_files:60,initial_files:62,final_objects:26,final_files:63},complete_inverse:{pairs:13,stages:stageN,positions:editN,pool_bodies:47},author529_reproductions:1,old_proof_or_source_suites:0,native_runs:0,python_syntax_execution:0,provider_original_requests:0,current_execution:null,current_native_acceptance:null};
}
