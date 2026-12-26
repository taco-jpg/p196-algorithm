function reviewEight18Tenth(input,fp) {
const {files,remoteBindings,authorities}=input;
const c=[];const ck=(label,pass,details)=>c.push({label,pass:pass===true,...(details===undefined?{}:{details})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=p=>JSON.parse(files[p]),norm=s=>s.replace(/\s+/g," ").trim();
const ids=Object.fromEntries(Object.entries(files).map(([p,b])=>[p,fp(b)]));
const ident=(p,r,label)=>{const a=ids[p];ck(label,!!a&&a.bytes===r.bytes&&a.sha256===r.sha256&&(!r.git_blob_sha1||a.git_blob_sha1===r.git_blob_sha1)&&(!r.mode||a.mode===r.mode));};
ck("all87 complete current bodies",Object.keys(files).length===87&&remoteBindings.length===87);
ck("actual candidate commit and parent",authorities.commit.sha==="ca99c1896aedfe1ea893bbfc80fab73f24048517"&&authorities.commit.parents.length===1&&authorities.commit.parents[0].sha==="2fa93814858a0c278a3b5b66c6df55d4faca0ba4");
ck("actual whole tree",authorities.commit.commit.tree.sha==="bff945c7bef373039a36bebad5c229eeac0a683a");
ck("complete actual packet",authorities.packet.sha==="a174055aa207e0c738977a4280221fd039f80b79"&&authorities.packet.truncated===false&&authorities.packet.tree.filter(x=>x.type==="blob").length===87);
ck("exact83 source completion additions",authorities.delta.files.length===83&&authorities.delta.files.every(x=>x.status==="added"&&x.filename.startsWith("research/checkpoints/f86-eight18-tenth-correlated-source-20261225/"))&&authorities.delta.total_commits===1);
for(const r of remoteBindings){ident(r.path,r,"complete body "+r.path);ck("current actual Git "+r.path,r.passed===true&&r.actual_git===ids[r.path].git_blob_sha1&&r.actual_mode==="100644"&&r.actual_size===ids[r.path].bytes);}
for(const m of ["BODY_BINDINGS.json","SOURCE_MANIFEST.json"]){const a=parse(m).files;ck(m+" exact count",a.length===(m.startsWith("BODY")?85:86));ck(m+" unique paths",new Set(a.map(x=>x.path)).size===a.length);for(const r of a)ident(r.path,r,m+" "+r.path);}
const src=files["draft/OuterElevenTenEightEighteenTenthSupport.lean.txt"],audit=files["draft/FullTypeAudit.lean.txt"],prior=files["reference/pending/Eight18.lean.txt"],pub=parse("FULL_PUBLIC_TYPES.json"),comp=parse("PROOF_COMPOSITION.json");
ident("draft/OuterElevenTenEightEighteenTenthSupport.lean.txt",{bytes:30818,sha256:"f33522314e130edd72e1ed59de59e5869e502ed2809e0af8ee47215e16c8735e"},"exact candidate source");
ident("draft/FullTypeAudit.lean.txt",{bytes:2432,sha256:"c6b889bb36ffe82e1c16823c37cdf30dfa5f021b1f51c971940841930330c7ea"},"exact literal audit");
const endpoint="actual196_0001000_ten_eight_eighteen_tenth_support";
const signature=src.slice(src.indexOf("theorem "+endpoint)+"theorem ".length+endpoint.length,src.indexOf(" := by",src.indexOf("theorem "+endpoint))).trim();
const atype=audit.slice(audit.indexOf("\nexample")+"\nexample".length,audit.indexOf(" := by",audit.indexOf("\nexample"))).trim();
ck("complete public source type",norm(signature)===norm(pub.full_type));
ck("complete literal audit type",norm(atype)===norm(pub.literal_expanded_audit_type));
ck("support definitions exact",src.includes(pub.support_definitions.trim()));
ck("one public endpoint",eq([...src.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),[endpoint]));
ck("17 original binders14 original premises",pub.original_binders===17&&pub.original_premises===14&&[...pub.public_telescope.matchAll(/\(([A-Za-z][A-Za-z0-9]*)\s*:/g)].length===17);
ck("unchanged source telescope",signature.startsWith(pub.public_telescope.trim())&&norm(prior).includes(norm(pub.public_telescope)));
ck("five branch conditions remain conclusion implications",signature.includes("columnSum d L 4 = 9 → columnSum d L 5 = 8 →")&&signature.includes("columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 18 →"));
ck("no extra public width premise",pub.public_telescope.includes("(hL : 3 ≤ L)")&&!pub.public_telescope.includes("17 ≤ L"));
ck("audit uses exact original17 arguments",audit.includes("t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
for(const [name,body] of [["source",src],["audit",audit]]){ck(name+" forbidden proof escapes absent",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(strip(body)));ck(name+" autoImplicit false",body.includes("set_option autoImplicit false"));}
ck("ordinary Boolean soundness",src.includes("exact of_decide_eq_true h"));
ck("five literal row certificates",eq([...src.matchAll(/private theorem row_(\d+) : rowCheck \d+ = true := by\s+rfl/g)].map(x=>Number(x[1])),[0,1,2,3,9]));
const rowDecl=src.slice(src.indexOf("private def rowCheck"),src.indexOf("private theorem row_0"));
const bitTuples=[...rowDecl.matchAll(/check w ([01]) ([01]) ([01]) ([01])/g)].map(m=>m.slice(1).map(Number));
ck("sixteen distinct shared Boolean cut leaves",bitTuples.length===16&&new Set(bitTuples.map(JSON.stringify)).size===16);
ck("four bounded actual cut splits",["u hu","t ht","r hr","e he"].every(x=>src.includes("bit_cases "+x))&&src.includes("Bool.and_eq_true"));
const tuplesFrom=s=>[...s.matchAll(/\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)/g)].map(m=>m.slice(1).map(Number));
const rows=tuplesFrom(src.slice(src.indexOf("def tenthRows"),src.indexOf("def EighteenTenthSupport"))),arows=tuplesFrom(atype);
ck("exact33 literal support quadruples",rows.length===33&&new Set(rows.map(JSON.stringify)).size===33);
ck("all33 quadruples literally audited",eq(rows,arows));
ck("final99 specialization is a conclusion",pub.full_type.includes("EighteenTenthSupport")&&pub.support_definitions.includes("(w = 9 → q9 = 9 → (q10 = 5 ∨ q10 = 6) ∧ k = 0)"));
ck("ten scalar substitutions retain correlations",[...src.slice(src.indexOf("private theorem scalar_correlated_support"),src.indexOf("private theorem future_nine_three_impossible")).matchAll(/^  subst ([A-Za-z0-9]+)/gm)].length===10);
ck("grown B9 formula retains reflected carry into Q9",src.includes("let b9 := q9 + (q9 + qe) / 10")&&src.includes("Q U L 9 + (Q U L 9 + carry (Q U L) (L - 10)) / 10"));
ck("two SAME grown-row adjacency guards",src.includes("PriorTail w m.ua m.q9 ∧ Compatible 0 m.b9 ∧ Compatible m.b9 m.b10"));
ck("actual four reflected cuts",["row_bit U L hU (L - 11)","row_bit (T U L) L hT (L - 11)","row_bit (R U L) L hR (L - 11)","row_bit (Q U L) L hQ (L - 11)"].every(x=>src.includes(x)));
function sizedSlice(s,start,bytes){let k=start,n=0;while(k<s.length&&n<bytes){const cp=s.codePointAt(k),w=cp>65535?2:1;n+=cp<128?1:cp<2048?2:cp<65536?3:4;k+=w;}return n===bytes?s.slice(start,k):null;}
ck("22 existing private declarations copied as new private source",comp.reused_private_declarations.length===22);
for(const r of comp.reused_private_declarations){const re=new RegExp("private theorem "+r.name+"\\b");const a=src.search(re),b=prior.search(re),sa=sizedSlice(src,a,r.identity.bytes),sb=sizedSlice(prior,b,r.identity.bytes);ck("exact copied private "+r.name,a>=0&&b>=0&&sa===sb&&fp(sa).sha256===r.identity.sha256);}
for(const b of parse("API_BINDINGS.json").bindings){ck("actual API provider "+b.declaration_spelling,files[b.packet_file]!==undefined&&ids[b.packet_file].sha256===b.source_sha256&&files[b.packet_file].includes(b.header));}
const graph=parse("EXACT_SOURCE_CLOSURE.json"),nodes=new Map(graph.nodes.map(n=>[n.module,n]));
ck("45-node exact closed graph",nodes.size===45&&eq(graph.counts,{nodes:45,project_edges:81,standard_edges:5})&&graph.missing.length===0&&graph.cycles.length===0&&graph.unreachable.length===0);
const pe=[],se=[];
for(const n of nodes.values()){ident(n.source.packet_file,n.source,"graph source "+n.module);const imports=[...files[n.source.packet_file].matchAll(/^import\s+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));ck("literal imports "+n.module,eq(imports,n.imports));for(const im of imports){if(im.startsWith("P196.")){pe.push([n.module,im]);ck("resolved edge "+n.module+" -> "+im,nodes.has(im));}else se.push([n.module,im]);}}
ck("actual graph edge counts",pe.length===81&&se.length===5);
const seen=new Set(),active=new Set();let cycle=false;function visit(m){if(active.has(m)){cycle=true;return;}if(seen.has(m))return;active.add(m);for(const im of nodes.get(m).imports)if(nodes.has(im))visit(im);active.delete(m);seen.add(m);}visit(pub.module);
ck("recomputed graph reachability and acyclicity",seen.size===45&&!cycle);
const authority=parse("authority/ACCEPTED_INPUTS43.json"),records=authority.imports;ck("43 accepted authority import rows",records.length===43&&authority.records.length===0);
for(const r of records){const n=nodes.get(r.module);ck("original authority source "+r.module,!!n&&n.source.sha256===r.source.sha256&&n.object_sha256===r.object.sha256);}
ck("historical pending dependency not silently promoted",graph.accepted_inputs===43&&graph.pending_inputs===1&&graph.new_modules===1&&graph.pending_promoted_to_accepted===false&&parse("PENDING_DEPENDENCY.json").accepted_input_provider===null);
const model=parse("model/RESULT.json");
ck("original model result exact identity",ids["model/RESULT.json"].bytes===42702&&ids["model/RESULT.json"].sha256==="d2babf382a3ee7e133f0a444d2d248fefea1f6e8e746e26dfd41e87745b59eb0");
ck("original80-row result census",model.assignment_count===80&&model.rows.length===80&&model.guarded_count===60&&model.rejected_count===20&&model.rows.filter(x=>x.passed).length===60);
const domains=new Set(model.rows.map(x=>[x.w,x.cuts.u,x.cuts.t,x.cuts.r,x.cuts.e].join(",")));
ck("retained result exact bounded domain",domains.size===80&&model.rows.every(x=>[0,1,2,3,9].includes(x.w)&&Object.values(x.cuts).length===4&&Object.values(x.cuts).every(v=>v===0||v===1)));
for(const r of model.rows)ck("recorded guard conjunction "+r.index,r.passed===Object.values(r.guards).every(x=>x===true));
const project=xs=>[...new Map(xs.map(x=>[JSON.stringify(x),x])).values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
const q=project(model.rows.filter(x=>x.passed).map(x=>[x.w,x.q9,x.q10,x.k]));
ck("original recorded34 tuple projection",q.length===34&&eq(q,model.quadruples));
ck("source33 removes only symbolic forbidden triple",eq(rows,q.filter(x=>!(x[0]===9&&x[1]===9&&x[2]===3))));
ck("historical29 observations not novel",model.historical_comparison.historical_count===29&&model.historical_comparison.current_count===30&&eq(model.historical_comparison.current_only,[[9,9,3]])&&model.historical_comparison.historical_only.length===0&&model.historical_comparison.historical_model_reexecuted===false&&model.historical_comparison.historical_triples_claimed_as_new_discovery===false);
ck("symbolic extra-case exclusion separately applied",src.includes("False.elim (future_nine_three_impossible (Q U L) L hL hQ hg h0 h1")&&src.includes("hsmall hQ7 hQ8 hBad.2.1 hBad.2.2"));
ck("original h2 and terminal palindrome feed SAME future constraints",src.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal")&&src.includes("canonical_three_nongrowth_small")&&src.includes("canonical_three_nongrowth_adjacent")&&src.includes("hFuture.2"));
ck("no theorem evaluation claimed in review",true);
return {schema:1,status:c.every(x=>x.pass)?"PASS_UNCOMPILED_INDEPENDENT_SOURCE_REVIEW":"BLOCKED",checks:c,check_count:c.length,failed:c.filter(x=>!x.pass),new_model_evaluations:0,Lean_calls:0,official_checker_calls:0,original_provider_requests:0};
}
