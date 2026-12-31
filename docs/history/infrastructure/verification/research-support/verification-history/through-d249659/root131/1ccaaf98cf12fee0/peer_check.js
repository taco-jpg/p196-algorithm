function check103119Peer(x) {
  const checks=[];const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const bytes=s=>encodeURIComponent(s).replace(/%[A-F\d]{2}/g,"_").length;
  const norm=s=>s.replace(/\s+/g,"");
  const P=x.plan, O=x.origin, S=x.source, A=x.audit, C=x.contracts;
  const target=P.targets[0], module=target.module;
  add("one target and exact proposed counts",P.accepted_provider_count===138&&P.pending_provider_count===0&&P.target_count===1&&P.node_count===139&&P.project_import_edges===210);
  add("source full bytes and hash",bytes(S)===target.source.bytes&&sha256(S)===target.source.sha256);
  add("audit full bytes and hash",bytes(A)===target.audit.bytes&&sha256(A)===target.audit.sha256);
  add("source pins unchanged from public contracts",JSON.stringify(target.source)===JSON.stringify(C.source));
  add("audit pins unchanged from public contracts",JSON.stringify(target.audit)===JSON.stringify(C.audit));
  add("source remains explicitly uncompiled",S.includes("SOURCE_ONLY_UNCOMPILED")&&target.status==="SOURCE_ONLY_UNCOMPILED");
  add("no deferred proof or custom axiom command",!/\b(sorry|admit|native_decide|sorryAx)\b/.test(S+A)&&!/^\s*(?:axiom|opaque|constant)\s/m.test(S));
  add("exact public declaration retained",S.includes(C.theorem_header+" := by"));
  add("exact public theorem audit retained",A.includes(C.theorem_audit));
  add("public theorem has only canonical and head premises",/^theorem previous_ten_three_eleven_nine\s+\(t n : Nat\) \(d : Nat → Nat\)\s+\(can : Canonical \(orbit 196 t\) d n\)\s+\(head : wordPrefix \(columnSum d n\) 4=\[10,3,11,9\]\) :\s+TenThreeElevenNineEarlierAt t n d$/.test(C.theorem_header));
  add("whole predicate declaration unchanged",S.includes(C.predicate_decl));
  const pred=S.match(/def TenThreeElevenNineEarlierAt[\s\S]*?: Prop :=\n([\s\S]*?)\ntheorem previous_ten_three_eleven_nine/);
  const ax=A.slice(A.indexOf("example "));
  const exp=ax.match(/=\n  \(([\s\S]*?)\) := rfl/);
  add("whole predicate expanded in audit by rfl",!!pred&&!!exp&&norm(pred[1])===norm(exp[1]));
  add("one theorem and one predicate imported axioms requested",(A.match(/^#print axioms /gm)||[]).length===2&&A.includes("#print axioms "+module.replace(/^P196\./,"")+".previous_ten_three_eleven_nine")&&A.includes("#print axioms "+module.replace(/^P196\./,"")+".TenThreeElevenNineEarlierAt"));
  add("canonical predecessor is common outside mode disjunction",C.predicate_decl.indexOf("Canonical (orbit 196 (t-1)) r R")<C.predicate_decl.indexOf("((R=n"));
  add("whole nextColumns map retained",C.predicate_decl.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
  add("both mode alternatives retained",C.predicate_decl.includes("((R=n ∧ 9≤R")&&C.predicate_decl.includes("(R+1=n ∧ carry (columnSum r R) R=1"));
  add("growing first low carry remains zero",C.predicate_decl.includes("OverflowTail [3,11,9] (segment (columnSum r R) 1 3) 9 0 1")&&C.predicate_decl.includes("∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2"));
  add("all eight actualState cuts retained",(C.predicate_decl.match(/actualState R /g)||[]).length===8);
  add("both small growing width implications retained",C.predicate_decl.includes("(R=7 → b=0 ∧ f=a) ∧ (R=8 → f=b)"));
  const pk=Object.keys(P.providers),gk=Object.keys(P.graph),top=P.topological_order;
  add("all accepted rows literally reused",pk.length===138&&pk.every(k=>JSON.stringify(P.providers[k])===JSON.stringify(O.providers[k])));
  add("all original qualifications retained",pk.every(k=>JSON.stringify(P.providers[k].authority)===JSON.stringify(O.providers[k].authority)));
  add("no pending providers",Object.keys(P.pending_providers).length===0);
  add("graph has exactly providers and target",gk.length===139&&gk.every(k=>k===module||pk.includes(k)));
  add("topological order covers every node once",top.length===139&&new Set(top).size===139&&top.every(k=>gk.includes(k)));
  add("all P196 import edges closed and ordered",gk.every(k=>P.graph[k].filter(d=>d.startsWith("P196.")).every(d=>gk.includes(d)&&top.indexOf(d)<top.indexOf(k))));
  add("210 P196 import edges counted",gk.reduce((n,k)=>n+P.graph[k].filter(d=>d.startsWith("P196.")).length,0)===210);
  add("target imports exactly match source",JSON.stringify(S.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)))===JSON.stringify(target.imports)&&JSON.stringify(P.graph[module])===JSON.stringify(target.imports));
  add("provider graph matches literal accepted imports",pk.every(k=>JSON.stringify(P.graph[k])===JSON.stringify(P.providers[k].imports)));
  add("original plan full pin matches",bytes(x.origin_text)===P.literal_origin_plan.bytes&&sha256(x.origin_text)===P.literal_origin_plan.sha256);
  add("19 existing APIs present",x.apis.length===19);
  for(const api of x.apis) {
    const body=x.provider_sources[api.module], pin=P.providers[api.module]?.source;
    add("accepted API "+api.name,typeof body==="string"&&body.includes(api.declaration)&&bytes(body)===api.source_pin.bytes&&sha256(body)===api.source_pin.sha256&&JSON.stringify(pin)===JSON.stringify(api.source_pin));
  }
  const T=[10,3,11,9], ng=[];
  function step(i,q,lo,hi,lows,fars) {
    if(i===4){ng.push({source:q,low:lows,far:fars});return;}
    for(let v=0;v<=18;v++) for(let b=0;b<2;b++){
      const a=Math.floor((v+lo)/10);
      if(Math.floor((v+b)/10)!==hi||T[i]+10*(a+hi)!==2*v+lo+b)continue;
      step(i+1,q.concat(v),a,b,lows.concat(a),fars.concat(b));
    }
  }
  step(0,[],0,0,[],[]);
  add("independent NG cell composition gives one exact source",JSON.stringify(ng)===JSON.stringify([{source:[5,1,15,14],low:[0,0,1,1],far:[0,1,1,0]}]));
  const gr=[];
  function gstep(i,q,lo,hi,lows,fars) {
    if(i===4){gr.push({source:q,low:lows,far:fars});return;}
    for(let v=0;v<=18;v++)for(let b=0;b<2;b++){
      if(Math.floor((v+b)/10)!==hi)continue;
      if((v+lo)%10+(q.at(-1)+hi)%10!==T[i])continue;
      const a=Math.floor((v+lo)/10);
      gstep(i+1,q.concat(v),a,b,lows.concat(a),fars.concat(b));
    }
  }
  gstep(1,[9],0,1,[0],[1]);
  const expected=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let f=0;f<2;f++)
    expected.push({source:[9,13,7+9*a,2+9*b],low:[0,1,a,b],far:[1,a,b,f]});
  const sorted=z=>z.map(t=>JSON.stringify(t)).sort();
  add("independent G composition retains all eight profiles",JSON.stringify(sorted(gr))===JSON.stringify(sorted(expected)));
  const neutral=[];
  for(let v=0;v<=18;v++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
    if(a===Math.floor((v+1)/10)&&1===Math.floor((v+b)/10)&&9+10*(a+1)===2*v+1+b)neutral.push([v,a,b]);
  add("neutral output9 cell exact solution",JSON.stringify(neutral)==="[[14,1,0]]");
  add("NG width6 symmetry contradiction",ng.every(r=>r.source[2]!==r.source[3]));
  add("NG width7 shared carry contradiction",ng.every(r=>r.low[2]!==r.far[3]));
  add("NG width8 shared carry contradiction",ng.every(r=>r.low[3]!==r.far[3]));
  add("G width5 symmetry contradiction",gr.every(r=>r.source[1]!==r.source[3]));
  add("G width6 symmetry contradiction",gr.every(r=>r.source[2]!==r.source[3]));
  add("G width7 center parity and middle carry match statement",gr.filter(r=>r.source[3]%2===0&&r.low[2]===r.far[3]).every(r=>r.source[3]===2&&r.far[3]===r.low[2]));
  add("G width8 identical middle carry retained",gr.filter(r=>r.low[3]===r.far[3]).length===4);
  add("no false or global conjecture endpoint introduced",!C.theorem_header.includes("False")&&!C.predicate_decl.includes("False"));
  return {schema:"p196.distinct_source_peer.v1",candidate:target.source,audit:target.audit,
    status:"SOURCE_REVIEW_ONLY_NATIVE_PENDING",checks,passed:checks.filter(c=>c.pass).length,
    failed:checks.filter(c=>!c.pass).length,diagnostic_profiles:{ng,growing:gr},
    native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,object_acquisitions:0};
}