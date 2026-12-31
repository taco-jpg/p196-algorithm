function authorCZeroTransfer(I,H){
const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),pin=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),eq=(a,b)=>same(pin(a),pin(b)),add=(id,pass)=>checks.push({id,pass:!!pass});
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
function parse(raw){const s=strip(raw),m=[...s.matchAll(/^(private )?(def|theorem) (\w+)\b/gm)],out={};for(let i=0;i<m.length;i++){const x=s.slice(m[i].index,i+1<m.length?m[i+1].index:s.length).split(/\n(?:#|end )/)[0].trim(),j=x.indexOf(":=");if(j<0)throw Error("declaration");out[m[i][3]]={kind:m[i][2],private:!!m[i][1],header:x.slice(m[i][0].length,j).trim(),body:x.slice(j+2).trim()};}return out;}
function binders(h){let depth=0;for(let i=0;i<h.length;i++){if("({[".includes(h[i]))depth++;if(")}]".includes(h[i]))depth--;if(h[i]===":"&&depth===0)return h.slice(0,i).trim();}throw Error("type");}
function file(prefix,expectedTypes,expectedDefs){const s=I[prefix+"Source"],f=I[prefix+"Full"],a=I[prefix+"Imported"],C=JSON.parse(I[prefix+"Contracts"]),P=JSON.parse(I[prefix+"Plan"]),T=P.targets[0],D=parse(s),pub=Object.entries(D).filter(([n,x])=>!x.private),ns=C.module.slice(5),tag=prefix+":";
add(tag+"source-pin",eq(H.pin(s),T.source));add(tag+"full-pin",eq(H.pin(f),T.audit));add(tag+"imported-pin",eq(H.pin(a),T.imported_audit));
add(tag+"public-counts",pub.filter(([n,x])=>x.kind==="theorem").length===expectedTypes&&pub.filter(([n,x])=>x.kind==="def").length===expectedDefs&&C.contracts.length===expectedTypes+expectedDefs);
for(const c of C.contracts){const n=c.name.split(".").at(-1),d=D[n];add(tag+"header:"+n,!!d&&!d.private&&norm(d.header)===norm(c.header));if(c.kind==="definition"){add(tag+"body:"+n,norm(d.body)===norm(c.body));add(tag+"full-definition:"+n,norm(f).includes(norm("example "+binders(c.header)+" : "+c.name+" "+c.arguments+" = ("+c.body+") := rfl")));}else add(tag+"full-type:"+n,norm(f).includes(norm("example "+c.header+" := "+c.name+" "+c.arguments)));}
const qs=(text,short)=>[...text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>short?ns+"."+x[1]:x[1]);add(tag+"source-query-order",same(qs(s,true),C.query_names));add(tag+"full-query-order",same(qs(f,false),C.query_names));add(tag+"imported-query-order",same(qs(a,false),C.query_names));add(tag+"imported-check-order",same([...a.matchAll(/^#check (\S+)$/gm)].map(x=>x[1]),C.query_names));const count=expectedTypes+expectedDefs;add(tag+"stage-contract",same(T.source_stage_query_contract,[count,0,count,count])&&same(C.source_stage_query_contract,[count,0,count,count]));
add(tag+"literal-imports",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),T.imports));
add(tag+"no-placeholder-evaluation",!/\b(?:sorry|admit|axiom|unsafe|native_decide|decide|fastPrefixPredecessors)\b/.test(strip(s)));
add(tag+"source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&T.object===null&&P.status==="SOURCE_ONLY_UNCOMPILED");
return{P,C,T,D};}
const core=file("core",2,1),consumer=file("consumer",3,2),P=consumer.P,O=JSON.parse(I.parentPlan),Old=parse(I.parentSource),V=JSON.parse(I.inverse),D=consumer.D;

add("complete-parent-retention",D[V.new_parent].body.endsWith(V.appended_inside_same_older_existential.trim())&&D[V.new_parent].body.slice(0,-V.appended_inside_same_older_existential.length).trim()===Old[V.old_parent].body);
add("complete-outer-retention",D[V.new_outer].body.replaceAll(V.new_parent,V.old_parent)===Old[V.old_outer].body);
add("inverse-pins",eq(V.old_source,H.pin(I.parentSource))&&eq(V.new_source,H.pin(I.consumerSource))&&V.checks.parent_inverse_exact&&V.checks.outer_inverse_exact);
add("only-new-c0-guard",V.appended_inside_same_older_existential.startsWith("\n    ∧ (c=0 →"));
add("previous-c1a1-preserved",D[V.new_parent].body.includes("∧ (c=1 → a=1 →")&&D[V.new_parent].body.includes("actualState n (columnSum d n) 7=⟨0,1,0,-1,true⟩"));
add("no-current-carry-or-state",!V.appended_inside_same_older_existential.includes("carry (columnSum currentDigits")&&!V.appended_inside_same_older_existential.includes("actualState n (columnSum currentDigits"));
add("no-private-current-carry-input",!D.refine_parent.header.includes("carry (columnSum currentDigits"));
add("same-R-ports-one",D.refine_parent.body.includes("have aOne : a=1 := zeroForcesOne cZero")&&D.refine_parent.body.includes("exact ⟨low6.trans bOne,far6.trans aOne⟩"));
add("old-seventh-bounds-used",D.refine_parent.body.includes("(zeroSeventh cZero).2"));
add("same-core-functions",norm(D.refine_parent.body).includes("c_zero_one_seventh_transfer (columnSum e n) (columnSum d n) (columnSum currentDigits n) n (by omega) ad parentAd maps parentMaps zero parentZero rPorts.1 rPorts.2 (parentLow6.trans cZero) parentFar6 bounds.1 bounds.2"));
add("same-iff-bits",norm(D.refine_parent.body).includes("c_zero_one_seventh_nine_iff (columnSum e n 6) (columnSum d n 6) (columnSum currentDigits n 6) (carry (columnSum e n) 7) (carry (columnSum d n) 7) (carry (columnSum e n) (n-7)) (carry (columnSum d n) (n-7)) table"));
add("outer-fields-discharge-helper",norm(D.five_nine_ten_fifteen_nine_nine_seventh_transfers_of_history.body).includes("refine_parent (t-1) n c e d earlier ad maps zero low6 far6"));
add("actual-six-original-inputs",norm(D.actual_five_nine_ten_fifteen_nine_nine_seventh_transfers.header)==="(t n : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) : "+V.new_outer+" t n d");
add("actual-reuses-old-caller",D.actual_five_nine_ten_fifteen_nine_nine_seventh_transfers.body.includes("(actual_five_nine_ten_fifteen_nine_nine_neutral_cone_transfer t n d room can head)"));
const primitive=core.D.c_zero_one_seventh_transfer.body;
add("two-original-bounds",(primitive.match(/carry_bounded /g)||[]).length===2);
add("two-original-recurrences",(primitive.match(/folded_carry_transition /g)||[]).length===2);
add("two-original-emissions",(primitive.match(/folded_emission_no_overflow /g)||[]).length===2);
add("both-map-directions",primitive.includes("(mapR 6 (by omega)).symm.trans")&&primitive.includes("(mapP 6 (by omega)).symm.trans"));
add("core-no-current-admissibility-or-carry",!core.D.c_zero_one_seventh_transfer.header.includes("carry qCurrent")&&!core.D.c_zero_one_seventh_transfer.header.includes("Admissible n qCurrent"));

for(const[n,r]of Object.entries(O.providers))add("literal-original:"+n,same(P.providers[n],r));
for(const[n,r]of Object.entries(O.pending_providers))add("literal-pending:"+n,same(P.pending_providers[n],r));
add("literal-parent-target",same(P.pending_providers[O.targets[0].module],O.targets[0]));
add("literal-core-target",same(P.pending_providers[core.T.module],core.T));
add("literal-one-foundation-overlap",Object.keys(core.P.providers).length===1&&same(core.P.providers["P196.Foundations.LychrelDigitSums"],P.providers["P196.Foundations.LychrelDigitSums"]));
const records={...P.providers,...P.pending_providers,[consumer.T.module]:consumer.T},nodes=Object.keys(records),edges=Object.entries(P.graph).flatMap(([n,ds])=>ds.filter(x=>x.startsWith("P196.")).map(x=>[n,x])),index=new Map(P.topological_order.map((n,i)=>[n,i]));
add("183-nodes",Object.keys(P.providers).length===153&&Object.keys(P.pending_providers).length===29&&nodes.length===183&&P.node_count===183&&P.reachable_node_count===183);
add("285-edges",edges.length===285&&P.project_import_edges===285);
add("whole-graph-literal",Object.keys(P.graph).length===183&&nodes.every(n=>same(P.graph[n],records[n].imports)));
add("topology",index.size===183&&nodes.every(n=>index.has(n))&&edges.every(([a,b])=>index.get(b)<index.get(a)));
const seen=new Set();function visit(n){if(seen.has(n))return;seen.add(n);for(const d of P.graph[n]??[])if(d.startsWith("P196."))visit(d);}visit(consumer.T.module);add("whole-reachable",seen.size===183&&nodes.every(n=>seen.has(n)));
add("core-minimal-2-1",core.P.node_count===2&&core.P.reachable_node_count===2&&core.P.pending_provider_count===0&&core.P.project_import_edges===1);
add("no-native-either",P.native_actions===0&&P.provider_replays===0&&P.object_acquisitions===0&&core.P.native_actions===0&&core.P.provider_replays===0&&core.P.object_acquisitions===0);
function expression(expr,v){if(!/^[A-Za-z0-9+* ]+$/.test(expr))throw Error("Unexpected table arithmetic");return expr.trim().split("+").map(x=>x.trim().split("*").map(t=>/^\d+$/.test(t)?Number(t):v[t]).reduce((a,b)=>a*b,1)).reduce((a,b)=>a+b,0);}
function rowValue(s,v){return s.trim().replace(/^\(/,"").replace(/\)$/,"").split("∧").every(atom=>{const m=atom.trim().match(/^([^=<]+)(=|<)([^=<]+)$/);if(!m)throw Error("Table atom:"+atom);const a=expression(m[1],v),b=expression(m[3],v);return m[2]==="="?a===b:a<b;});}
const rows=core.D.CZeroOneSeventhTable.body.trim().replace(/^B<2 ∧ J<2 ∧ rLow=1 ∧ pLow=0 ∧\s*\(/,"").replace(/\)$/,"").split("∨");
const iff=core.D.c_zero_one_seventh_nine_iff.header.split("↔")[1].trim();
add("six-table-rows",rows.length===6);add("one-nine-conjunction",!iff.includes("∨")&&iff.startsWith("x=11 ∧ y=4 ∧"));
add("all-rows-low-ports",core.D.CZeroOneSeventhTable.body.startsWith("B<2 ∧ J<2 ∧ rLow=1 ∧ pLow=0 ∧"));
add("previous-c1a0-preserved",D[V.new_parent].body.includes("∧ (c=1 → a=0 →")&&D[V.new_parent].body.includes("COneZeroSeventhTable"));
add("fixed-actual-low-ports",D.refine_parent.body.includes("have rLow7 : carry (columnSum e n) 7=1 := table.2.2.1")&&D.refine_parent.body.includes("have pLow7 : carry (columnSum d n) 7=0 := table.2.2.2.1"));
const scalar=[];
for(let x=9;x<=14;x++)for(let B=0;B<2;B++)for(let J=0;J<2;J++){
const y=(x+1)%10+(x+B)%10,z=y%10+(y+J)%10,rLow=Math.floor((x+1)/10),pLow=Math.floor(y/10),v={x,y,z,rLow,pLow,B,J},valid=Math.floor((x+B)/10)===1&&Math.floor((y+J)/10)===0,matches=rows.map((row,i)=>rLow===1&&pLow===0&&rowValue(row,v)?i:null).filter(i=>i!==null),nineCase=rowValue(iff,v);
add("local-table:"+x+":"+B+":"+J,(matches.length===1)===valid&&(valid||(matches.length===0)));
if(valid)add("local-nine-iff:"+x+":"+B+":"+J,nineCase===(z===9));
scalar.push({...v,original_local_equations_valid:valid,table_rows:matches,nine_case:nineCase});
}
add("nineteen-local-tuples",scalar.filter(x=>x.original_local_equations_valid).length===19);
add("one-local-nine-tuple",scalar.filter(x=>x.original_local_equations_valid&&x.z===9).length===1);
return{schema:"P196_C0_A1_CORE_SAME_AUTHOR_COMPARISON_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,checks,scalar_diagnostic:scalar,scope:"24 new bounded scalar diagnostics against the literal table body and iff header;19 satisfy the stated original local equations,one yields current6=9. No inverse/orbit/finite invariant regeneration or physical attainability claim.",native_lean_invocations:0};
}
return authorCZeroTransfer;