"use strict";
function checkShape(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[],check=(id,pass,evidence)=>{checks.push({id,pass:!!pass,evidence});if(!pass)throw Error(id);};
 const b=input.build_input,o=input.outputs;
 const P=new Function(b.parser_code+";return {decl,prop,compact,project,spine,afterArrows};")();
 for(const[n,x]of Object.entries(b.dependencies)){
   const p=pin(x.raw);check("input."+n+".bytes",p.bytes===x.pin.bytes,p.bytes);
   check("input."+n+".sha",p.sha256===x.pin.sha256,p.sha256);check("input."+n+".git",p.git_blob===x.pin.git_blob,p.git_blob);
 }
 for(const[n,x]of Object.entries(o)){
   const p=pin(x.raw);check("output."+n+".bytes",p.bytes===x.pin.bytes,p.bytes);
   check("output."+n+".sha",p.sha256===x.pin.sha256,p.sha256);check("output."+n+".git",p.git_blob===x.pin.git_blob,p.git_blob);
 }
 const built=new Function("input",input.builder)(JSON.parse(JSON.stringify(b)));
 for(const[n,x]of Object.entries(o))check("build."+n,built[n]===x.raw,"whole-byte equality");
 const rich=P.decl(b.dependencies.rich_source.raw,"theorem actual196_older_third_group3_matched_nine_exit");
 const actual=P.decl(o.source.raw,"theorem "+b.endpoint);
 const audit=P.decl(o.audit.raw,"example");
 check("full24.domain",P.compact(actual.domain)===P.compact(rich.domain),{arguments:actual.names});
 check("full24.arity",actual.names.length===24,24);
 check("audit.domain",P.compact(actual.domain)===P.compact(audit.domain),"same24");
 check("audit.result",P.compact(actual.result)===P.compact(audit.result),"entire literal conclusion");
 check("audit.exact.call",o.audit.raw.includes(b.module+"."+b.endpoint+" "+rich.names.join(" ")),"all24 original callers in order");
 check("single.public.endpoint",(o.source.raw.match(/^theorem /gm)||[]).length===1,b.endpoint);
 check("no.holes",!/\b(sorry|admit|native_decide|unsafe)\b/.test(o.source.raw+o.audit.raw),"static token scan");
 check("no.custom.axiom",!/^axiom\s/m.test(o.source.raw+o.audit.raw),"declaration scan");
 check("strict.options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(v=>o.source.raw.includes("set_option "+v)&&o.audit.raw.includes("set_option "+v)),"unchanged source/audit limits");
 const provenance=JSON.parse(o.provenance.raw);
 const path=provenance.retained_two_rank_projection.split(".").filter(Boolean).map(Number);
 const two=P.decl(b.dependencies.two_rank_source.raw,"theorem actual196_incoming_clock00111_two_rank_refined");
 const qualified=two.result.replace(/(?<!\.)\bretainedTriples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedTriples").replace(/(?<!\.)\bretainedQuadruples\b/g,"ActualElevenTwoRankRefinedClock00111.retainedQuadruples");
 function canon(n){return n.kind==="atom"?["atom",P.compact(n.raw)]:["and","or","arrow"].includes(n.kind)?[n.kind,canon(n.left),canon(n.right)]:[n.kind,P.compact(n.binders),canon(n.body)];}
 const rt=P.prop(rich.result),qt=P.prop(qualified);
 check("retained.two.rank.projection",JSON.stringify(canon(P.project(rt,path)))===JSON.stringify(canon(qt)),{path});
 check("retained.two.rank.exact.path",path.length===17&&path.every(x=>x===1),path);
 check("projection.used",o.source.raw.includes("have hTwo := hOld"+provenance.retained_two_rank_projection),"actual literal retained parent");
 const roots=P.spine(P.afterArrows(rt.right,["r = 6","columnSum d L 5 = 14","wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"]));
 check("rich.top.roots",roots.length===3&&roots[2].kind==="exists",roots.map(x=>x.kind));
 const jk=roots[2],jkfields=P.spine(jk.body),rows=P.spine(jkfields[0]);
 check("same.J.canonical",P.compact(rows[0].raw)==="Canonical(orbit196(t-6))jJ",rows[0].raw);
 check("same.K.canonical",P.compact(rows[1].raw)==="Canonical(orbit196(t-7))kK",rows[1].raw);
 check("J.C.width",P.compact(rows[2].raw)==="J=C",rows[2].raw);
 check("K.J.width",P.compact(rows[3].raw)==="K=J",rows[3].raw);
 check("rows.full15",rows.length===15,rows.length);
 const m=jkfields[1],mfields=P.spine(m.body),mf=P.spine(mfields[0]);
 check("same.M.canonical",P.compact(mf[0].raw)==="Canonical(orbit196(t-8))mN",mf[0].raw);
 check("K.N.width",P.compact(mf[1].raw)==="K=N+1",mf[1].raw);
 check("L.N.width",P.compact(mf[2].raw)==="L=N+4",mf[2].raw);
 check("N.lower",P.compact(mf[3].raw)==="13≤N",mf[3].raw);
 const sex=mfields[mfields.length-1],sf=P.spine(sex.body),vex=sf[1],vf=P.spine(vex.body),wex=vf[1],wf=P.spine(wex.body);
 check("same.W.canonical",P.compact(P.spine(wf[0])[0].raw)==="Canonical(orbit196(t-11))wQ",P.spine(wf[0])[0].raw);
 const extra=wf[1];
 check("M1.guard",extra.kind==="arrow"&&P.compact(extra.left.raw)==="columnSummN1=11",extra.left.raw);
 const xfields=P.spine(extra.right.body);
 check("extra18.retained",xfields.length===18,xfields.length);
 const exit=xfields[17],exitBody=P.afterArrows(exit,["wordPrefix (columnSum w Q) 6 = [1,6,8,5,6,14]","columnSum f U 5 = 6"]);
 const ef=P.spine(exitBody);
 check("rich.exit.eight.parts",ef.length===8,ef.map(x=>x.kind));
 const six=P.spine(ef[0]);
 check("F6.nine.projection",P.compact(six[4].raw)==="(columnSumfU)6=9",six[4].raw);
 check("same.saved.stop",ef[7].kind==="exists",ef[7].binders);
 const detailed=P.spine(ef[7].body),richStop=P.spine(detailed[0]),stop=P.spine(richStop[0]);
 check("strict.stop.projection",P.compact(richStop[1].raw)==="matchedStop<N-5",richStop[1].raw);
 check("stop.not.nine",P.compact(stop[2].raw)==="(columnSumkK)matchedStop≠9",stop[2].raw);
 check("stop.previous.nine",P.compact(stop[3].raw).includes("matchedColumn<matchedStop→(columnSumkK)matchedColumn=9"),stop[3].raw);
 check("midpoint.retained",P.compact(detailed[1].raw)==="2*matchedStop≤N",detailed[1].raw);
 const cdecl=P.decl(b.dependencies.center_source.raw,"theorem physical_matched_nine_exact_center");
 check("center.supplier.37",cdecl.names.length===37,cdecl.names.length);
 const ct=P.prop(cdecl.result),cx=P.spine(ct.right.body),cr=P.spine(cx[0]),center=P.spine(cx[2].right);
 check("center.result.same.stop",cr.length===8&&cx.length===3,{rich_fields:cr.length,center_fields:cx.length});
 check("center.F16.projection",P.compact(center[4].raw)==="fcut=16",center[4].raw);
 check("center.interval.projection",cr[3].kind==="forall"&&cr[3].raw.includes("f i=9"),cr[3].raw);
 const centerCall=b.fragments.centerCall;
 const originalCall=b.dependencies.rich_source.raw.slice(b.dependencies.rich_source.raw.indexOf("    ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint"),b.dependencies.rich_source.raw.indexOf("  have hRich := hWrapped.1"));
 check("center.call.exact37",centerCall.replace("ResidualThirdMatchedNineCenter.physical_matched_nine_exact_center","ResidualThirdMatchedNineMidpoint.physical_matched_nine_first_exit_midpoint")===originalCall,"all37 caller expressions unchanged");
 check("helpers.literal",b.dependencies.rich_source.raw.includes(b.fragments.reuseHelpers.trim())&&o.source.raw.includes(b.fragments.reuseHelpers),"two complete private canonical-map declarations");
 check("maps.literal",b.dependencies.rich_source.raw.includes(b.fragments.mapBlock)&&o.source.raw.includes(b.fragments.mapBlock),"complete original canonical/API argument preparation");
 check("canonical.helpers.visible",o.source.raw.includes("private theorem same_canonical_next_columns")&&o.source.raw.includes("private theorem same_actual_adjacent_columns"),"local visibility preserved");
 const line=b.dependencies.two_rank_source.raw.split("\n").find(x=>x.startsWith("def retainedQuadruples "));
 const tupleRe=/\((\[[\d,]+\]),(\[[\d,]+\]),(\[[\d,]+\]),(\[[\d,]+\])\)/g;
 const tuples=[...line.matchAll(tupleRe)].map(m=>m.slice(1).map(JSON.parse));
 check("existing.table11",tuples.length===11,tuples.length);
 const A=[9,16,11,9,13],C=[4,14,2,16,8],F=[18,16,13,5,17];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 let matched=0;
 for(let i=0;i<tuples.length;i++){
   const p=tuples[i],ante=eq(p[0],A)&&eq(p[3],C);if(ante)matched++;
   check("table.projection."+i,!ante||eq(p[1],F),{row:p,antecedent:ante});
 }
 check("table.unique.supplied.prefix",matched===1,matched);
 check("table.no.new.classification",b.fragments.tableHelper.includes("retainedQuadruples.all")&&!b.fragments.tableHelper.includes("prefixPredecessors"),"projection of existing accepted list only");
 check("prefix.r6",o.source.raw.includes("simpa only [hr6, Nat.reduceAdd] using hAPrefix"),"A4=13 from existing A prefix");
 check("prefix.SAME.f",o.source.raw.includes("wordPrefix (columnSum f U) 5=[18,16,13,5,17]"),"original caller f,U");
 check("guards.no.new.domain",actual.domain===rich.domain,"all added conditions remain conclusion-side");
 const result=P.prop(actual.result),outer=P.afterArrows(result,["r=6","columnSum d L 5=14","wordPrefix (columnSum c C) 5=[4,14,2,16,8]"]);
 check("output.same.witness.names",outer.kind==="exists"&&P.compact(outer.binders)==="(jkmw:Nat→Nat)(JKNQ:Nat)",outer.binders);
 const of=P.spine(outer.body);
 check("output.four.canonicals",of.slice(0,4).every(x=>x.raw.startsWith("Canonical")),of.slice(0,4).map(x=>x.raw));
 check("output.all.widths",of.slice(4,10).map(x=>P.compact(x.raw)).join("|")==="J=N+1|K=N+1|C=N+1|B=N+1|U=N+1|L=N+4",of.slice(4,10).map(x=>x.raw));
 const inner=P.afterArrows(of[11],["columnSum m N 1=11","wordPrefix (columnSum w Q) 6=[1,6,8,5,6,14]","columnSum f U 5=6"]);
 check("output.cut.exists",inner.kind==="exists"&&inner.binders==="cut",inner.binders);
 const cf=P.spine(inner.body);
 check("output.center.guarded",cf[5].kind==="arrow"&&P.compact(cf[5].left.raw)==="N=2*cut",cf[5].left.raw);
 const shape=P.spine(cf[5].right);
 check("shape.complete13",shape.length===13,shape.length);
 check("shape.same.canonical",P.compact(shape[2].raw)==="Canonical(orbit196(t-3))f(2*cut+1)",shape[2].raw);
 check("shape.admissible",P.compact(shape[3].raw)==="Admissible(2*cut+1)(columnSumfU)",shape[3].raw);
 check("shape.f5.six",P.compact(shape[9].raw)==="columnSumfU5=6",shape[9].raw);
 check("shape.interval.starts.six",shape[10].raw.includes("6≤i")&&shape[10].raw.includes("i<cut"),shape[10].raw);
 check("shape.center16",P.compact(shape[11].raw)==="columnSumfUcut=16",shape[11].raw);
 check("shape.late.bound.conclusion",P.compact(shape[12].raw)==="110≤t+6→14≤cut",shape[12].raw);
 check("stop.uniqueness.both.orders",o.source.raw.includes("by_cases hEarlier : cut<matchedStop")&&o.source.raw.includes("by_cases hLater : matchedStop<cut")&&o.source.raw.includes("subst cut"),"same retained matchedStop, no substitution by a new witness");
 check("interval.six.case",o.source.raw.includes("by_cases hSix : i=6")&&o.source.raw.includes("exact hSixFrame.2.2.2.2.1"),"initial point supplied by the same rich record");
 check("interval.later.cases",o.source.raw.includes("(hCutRich.2.2.2.1 i (by omega) hBefore).2.2.2.2"),"center supplier supplies the same F interval for7<=i<cut");
 check("center.final.field",o.source.raw.includes("hCenterRows.2.2.2.2.1"),"F16 from exact same center supplier");
 check("no.F15.promotion",actual.result.includes("columnSum f U 5=6 →")&&!actual.result.includes("columnSum f U 5=15 →"),"retained existing F6 guard");
 check("no.false.conclusion",!actual.result.includes("False"),"shape only; generic contradiction belongs to Root");
 const findings=[
 "Author source/API audit only; no Lean compilation, replay, or axiom admission has occurred.",
 "The public24 domain is byte-identical to the original richR3 caller list.",
 "The entire old theorem remains available unchanged through its import; this new endpoint is a narrow consequence rather than a replacement of its conclusions.",
 "The retained accepted two-rank result is reached by seventeen exact first projections from richR3.",
 "The already-accepted eleven-entry quadruple list projects to the unique F-prefix [18,16,13,5,17] under r6 and the third C-prefix; no predecessor classifier is rerun.",
 "The same canonical j/k/m/w witnesses and their widths are retained; the original caller f remains the only supplied F row.",
 "All third/group/M1/F5=6 guards remain conclusion-side. The F5=15 case is not promoted into the different reflected-carry frame.",
 "Two private canonical mapping helpers and the full37 argument preparation block are copied literally from reviewed richR3.",
 "The public center37 theorem is called with the original37 argument expressions, replacing only the prior midpoint endpoint.",
 "First-non-nine uniqueness identifies the new supplier's cut with the old matchedStop before center information is used.",
 "The interval starts at6 using the original F6=9 point; all later positions below the same cut come directly from the center supplier.",
 "Exact center equality gives canonical width2cut+1, admissibility, the complete fixed F prefix and Fcut16; global late time stays a conclusion-side guard yielding cut>=14.",
 "The source does not claim a centered-family contradiction, a first-hit selector, an actual196 occurrence, or elimination of unhandled branches.",
 "Complete builder/checker inputs were saved before their executions; no host, native, provider-original, controller, or ref action was performed."
 ];
 return {schema:"p196-actual-third-centered-shape-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",check_count:checks.length,findings_count:findings.length,checks,findings,outputs:Object.fromEntries(Object.entries(o).map(([n,x])=>[n,x.pin])),dependencies:Object.fromEntries(Object.entries(b.dependencies).map(([n,x])=>[n,x.pin])),execution:{kind:"Functions cloud JavaScript DATA",native:0,host:0,old_census:0,ref_mutations:0,provider_original:0}};
}
return checkShape(input);
