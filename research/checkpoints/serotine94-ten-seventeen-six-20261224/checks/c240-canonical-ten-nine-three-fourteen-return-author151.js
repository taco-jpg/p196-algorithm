(function review(input, U) {
"use strict";
const checks=[]; const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const identity=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
const s=input.source.raw,a=input.audit.raw,c=input.conservation;
const declarations=raw=>{const ms=[...raw.matchAll(/^(?:(?:private )?theorem|def) ([A-Za-z0-9_]+)(?=\s|\()/gm)];return ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:raw.search(/^end /m);if(end<m.index)end=raw.length;return {name:m[1],raw:raw.slice(m.index,end),header:raw.slice(m.index,raw.indexOf(":=",m.index)).trimEnd()};});};
const binders=h=>{const m=h.match(/^(?:private )?(?:theorem|def) [A-Za-z0-9_]+/),t=h.slice(m?m[0].length:0);let d=0,st=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)st=i;d++;}else if(t[i]===")"){d--;if(d===0){const g=t.slice(st+1,i),k=g.indexOf(":");if(k>=0)out.push(...g.slice(0,k).trim().split(/\s+/));}}else if(t[i]===":"&&d===0)break;}return out;};
const ds=declarations(s),by=new Map(input.context.map(r=>[r.module,r]));
check("selected source identity",identity(s,input.source.pin));
check("selected audit R1 identity",identity(a,input.audit.pin));
check("four public endpoints",ds.filter(d=>d.raw.startsWith("theorem ")).length===4&&(a.match(/^example(?=\s|$)/gm)||[]).length===4);
check("three retained predicates",ds.filter(d=>d.raw.startsWith("def ")).length===3);
check("default source options",(s.match(/^set_option .+$/gm)||[]).join("\n")==="set_option autoImplicit false\nset_option Elab.async false");
check("default audit options",(a.match(/^set_option .+$/gm)||[]).join("\n")==="set_option autoImplicit false\nset_option Elab.async false");
check("no admission shortcuts",!/\b(sorry|admit|native_decide|implemented_by|unsafe|axiom)\b/.test(s));
check("single owning namespace",(s.match(/^namespace /gm)||[]).length===1&&(s.match(/^end /gm)||[]).length===1);
check("no resource override",!/maxHeartbeats|maxRecDepth|maxRecursionDepth|set_option.*(linter|trace)/.test(s+a));
for(const e of input.interfaces){const d=ds.find(x=>x.name===e.short_name);check("source full header "+e.short_name,!!d&&d.header===e.complete_header&&U.eq(binders(d.header),e.ordered_inputs)&&e.explicit_inputs===e.ordered_inputs.length);check("audit full type "+e.short_name,a.includes("example"+e.complete_header.slice(("theorem "+e.short_name).length)+" :=\n  "+e.ordered_application));check("audit ordered application/query "+e.short_name,a.includes(e.ordered_application)&&a.includes(e.qualified_axiom_query));}
check("exact full counts",U.eq(input.interfaces.map(x=>x.explicit_inputs),[6,6,4,6]));
check("all22 explicit inputs",input.interfaces.reduce((n,x)=>n+x.explicit_inputs,0)===22);

for(const r of input.context){check("whole source identity "+r.module,identity(r.complete_text,r.pin));check("literal imports "+r.module,U.eq([...r.complete_text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),r.direct_imports));if(r.audit){const raw=r.audit.complete_text??r.audit.raw??input.inherited_audit_overlay.find(x=>x.module===r.module)?.raw;check("inherited audit identity "+r.module,typeof raw==="string"&&identity(raw,r.audit.pin??r.audit));}}
const edges=input.context.flatMap(r=>r.direct_imports.filter(x=>x!=="Std").map(to=>({from:r.module,to})));
check("18 nodes and33 edges",input.context.length===18&&edges.length===33&&U.eq(edges,input.graph.edges));
check("all import targets closed",edges.every(e=>by.has(e.from)&&by.has(e.to)));
const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const e of edges.filter(e=>e.from===m))visit(e.to);}visit(input.graph.root);
check("no unused context nodes",seen.size===input.context.length);
check("one Std external edge",input.graph.external_edges.length===1&&input.graph.external_edges[0].to==="Std");
check("new record has selected source",identity(by.get(input.graph.root).complete_text,input.source.pin));
for(const api of input.called_apis){const row=by.get(api.module),d=row?declarations(row.complete_text).find(x=>x.name===api.short_name):null;check("complete called API "+api.short_name,!!d&&d.header===api.complete_header&&U.eq(binders(d.header),api.ordered_inputs)&&api.explicit_inputs===api.ordered_inputs.length);}
check("13 exact called APIs",input.called_apis.length===13);
check("carry outer and applied counts",input.called_apis.find(x=>x.short_name==="carry_bounded").explicit_inputs===3&&input.called_apis.find(x=>x.short_name==="carry_bounded").applied_argument_count===5);
for(const d of input.called_definitions){const r=by.get(d.module);check("complete called definition "+d.name,!!r&&r.complete_text.includes(d.complete_definition));}
for(const [name,raw]of Object.entries(input.definitions))check("new definition "+name,ds.find(x=>x.name===name)?.raw===raw);
const apply=(raw,ops,reverse=false)=>{let out=raw;for(const op of [...ops].reverse()){const at=reverse?op.new_start:op.start,old=reverse?op.inserted:op.removed,now=reverse?op.removed:op.inserted;if(out.slice(at,at+old.length)!==old)throw Error("inverse span mismatch");out=out.slice(0,at)+now+out.slice(at+old.length);}return out;};
for(const x of c.four_component_inverses)check("component full inverse "+x.new_name,apply(x.old,x.operations)===x.selected&&apply(x.selected,x.operations,true)===x.old&&s.includes(x.selected));
check("three-edit predicate inverse",c.definition_extension.operations.length===3&&apply(c.definition_extension.old,c.definition_extension.operations)===c.definition_extension.selected&&apply(c.definition_extension.selected,c.definition_extension.operations,true)===c.definition_extension.old);
check("audit single-span inverse",c.audit_R1.operations.length===1&&apply(c.audit_R1.old.raw,c.audit_R1.operations)===a&&apply(a,c.audit_R1.operations,true)===c.audit_R1.old.raw);
check("unselected audit identity",identity(c.audit_R1.old.raw,c.audit_R1.old.pin));
check("unpublished duplicate-end draft",c.unselected_author_source_draft.recovered_exact&&identity(c.unselected_author_source_draft.raw,c.unselected_author_source_draft.pin)&&c.unselected_author_source_draft.raw.startsWith(s));
check("source component concatenation",c.source_construction.prefix+c.source_construction.declarations.map(x=>x.raw).join("")+c.source_construction.suffix===s);
for(const h of c.literal_helpers)check("literal helper "+h.name,h.donor===h.selected&&s.includes(h.selected));
check("nine literal helpers",c.literal_helpers.length===9);
check("all context overlap records literal",c.context_join.every(x=>x.source_equal&&x.whole_record_equal));
check("width helper donor exact",identity(c.width_helper_donor.record.complete_text,c.width_helper_donor.record.pin)&&c.width_helper_donor.runtime_import_added===false&&c.width_helper_donor.record.complete_text.includes(c.literal_helpers.find(x=>x.name==="supplied_actual_width_bounds").donor));

const f=c.whole_same_frontier;
check("20 retained frontier and45 total fields",f.old_fields.length===20&&f.new_fields.length===45&&f.new_fields[0]==="keepData"&&U.eq(f.old_fields.slice(1),f.new_fields.slice(1,20)));
check("late19 exact field42",f.new_fields[f.old_clock_position-1]==="oldClock");
check("five canonical choices",(s.match(/obtain ⟨[^\n]+⟩ := canonical_exists/g)||[]).length===5);
check("five physical transports",(s.match(/:= physical_step_of_orbit 196/g)||[]).length===5);
check("existing 5411 public reuse",s.includes("(actual196_no_five_four_eleven_ninth t j LJ canJ lateClock prefixJ)")&&!s.includes("physical_five_older_steps_no_five_four_eleven"));
check("exact time4 obstruction",s.includes("actual196_four_outer j LJ canJAtFour")&&s.includes("outer_four_ne_nine (columnSum j LJ 0) four prefixJ.2.1"));
check("bit1 incoming and whole growth",s.includes("LJ LH 1 haJ jh")&&s.includes("GrowingNineNineTwelveBitData (columnSum j LJ) LJ LH 1"));
check("both frontier rows",s.includes("LK 9 16 0 1 ∨")&&s.includes("LK 14 16 1 0"));
check("same frontier row projection",s.includes("exact incomingFour.2.2.2.2.2.2.2.2"));
check("same three-edge exit order",s.includes("LN LM LEll LK haN haM haEll nm mell ellk nine.1"));
check("surviving reflected zero",s.includes("have reflectedThird : carry (columnSum kPrev LK) (LK - 3) = 0 :=\n    rowFourteen.2.2.2.2.2.2"));
check("same full14 order",s.includes("LN LM LEll LK haN nm mell ellk rowFourteen.1 reflectedThird"));
check("complete full14 retained",s.includes("rowFourteen, fourteen, widthBounds, oldClock, decreases, nextBit, nextCases"));
check("exact same-width API call",s.includes("supplied_actual_width_bounds (t - 12) LM mPrev canM"));
check("late19 from inherited m width",s.includes("nineteen_return_clock t LM mWide widthBounds.2"));
check("correct carry coefficient bound",s.includes("carry_bounded (columnSum mPrev LM) LM haM.2.2.1\n      (LM - 2) (Nat.sub_le LM 2)"));
check("next local bit remains both cases",s.includes("carry (columnSum mPrev LM) (LM - 2) = 0 ∨")&&s.includes("carry (columnSum mPrev LM) (LM - 2) = 1"));
check("source constructor45 fields",s.includes("exact ⟨keepData, j, kPrev, LJ, LK, canJ, canK, clockJ, clockK,")&&s.includes("rowFourteen, fourteen, widthBounds, oldClock, decreases, nextBit, nextCases⟩"));
check("full6 wrapper uses same caller",s.includes("(actual196_ten_nine_three_return_frontier t h LH canH lateClock prefixH)"));
check("no ThreeEleven context overlay",!input.context.some(r=>/ThreeElevenFifteenSixOlderIncoming/.test(r.module)));
check("three original descriptors",input.original_bindings.length===3&&input.original_bindings.every(x=>by.get(x.module)?.pin.sha256===x.source_pin.sha256&&x.whole_original_binding));
check("historical separate IncomingPrefix retained",input.context.some(r=>r.module==="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"&&r.custody_lookup));
for(const r of input.peer_bindings)check("authenticated prior review "+r.key,identity(r.raw,r.pin));
check("native source-only",input.scope.new_modules===1&&c.native==="NOT_RUN"&&c.original_replays===0&&c.original_source_recompiles===0);
return {schema:"P196_CANONICAL_TEN_NINE_THREE_RETURN_AUTHOR_CHECKS_V1",status:checks.every(x=>x.pass)?"AUTHOR_PASS_SOURCE_ONLY":"AUTHOR_FINDINGS",check_count:checks.length,all_checks_pass:checks.every(x=>x.pass),checks,findings:checks.filter(x=>!x.pass),native:"NOT_RUN",independent_review:false};
})
