function checkA0ThirteenthIncomingSource(input,U) {
  "use strict";
  const checks=[];
  function need(v,name){checks.push({name,pass:v===true});if(v!==true)throw new Error(name);}
  function auth(x,name){
    need(x&&typeof x.body==="string"&&x.record!==null,name+" complete body");
    const got=U.rawIdentity(U.utf8Encode(x.body,4*1024*1024));
    U.assertIdentity(got,x.record,name);
    need(got.computed_git_blob===x.record.computed_git_blob,name+" whole byte identity");
    return got;
  }
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  const fixed={
    core:"7e13da2e8ec488752b8d36fd2422ab9c83cf25a7",
    actual:"e17942233ca5dc72148069f834f609474e41e3b8",
    audit_core:"4c3bd719672ebc146f037e724e6b10ea2ab44138",
    audit_actual:"366ae2f1d17980636b8502d29217f4a48c20c8cc"
  };
  need(input.schema==="p196-a0-thirteenth-incoming-source-input-v1","source input schema");
  need(input.status==="SOURCE_ONLY_UNCOMPILED","uncompiled status");
  need(Object.keys(input.selected).length===4,"four new complete files");
  for(const [role,pin] of Object.entries(fixed)){
    auth(input.selected[role],role);
    need(input.selected[role].record.computed_git_blob===pin,role+" frozen source");
    const s=input.selected[role].body;
    need(!/\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s),role+" no unchecked proof command");
    need(s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"),role+" explicit elaboration options");
    need(s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 100000"),role+" finite options");
  }
  const parentPins={
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    accepted_twelfth_exclusion:"83c8c006dca051780069838832fac7f66665802c",
    accepted_twelfth_exclusion_audit:"3ba9f2c02d782c0d1fa148f42fe5a8f139ee2896",
    twelfth_actual:"a93f758eca99f2e5d0273a0b58c5132dcc38fc8f",
    twelfth_core:"3ee5c0203cab5402c82c236f910c0cd0d6039ad2",
    eleventh_actual:"96216fd51dfc366cc37353d60997bc4cfa95971d",
    same_witness_predecessor:"c0d68ed90f506450f75c81cb708ece21ba481ff2",
    forward_prefix:"184ab69243849aff1ccc1cf83d5f2e69abb19f5d",
    tree0:"e67df34f67fd8800f7549e0733b242be34324fb2",
    tree1:"e8fc3151f65252daa0b29411f66444c55aeef128",
    tree:"46db660016cf59b08212b170d08a1fcf6f1dd273",
    lookup_definition:"f1234771c7942a5af9dc0f08731f2f2c1e9818c0"
  };
  for(const[role,pin]of Object.entries(parentPins)){
    auth(input.dependencies[role],"dependency "+role);
    need(input.dependencies[role].record.computed_git_blob===pin,"literal dependency "+role);
  }
  auth(input.dependencies.word_code,"wordCode source");
  auth(input.utility,"utility");
  auth(input.accepted_a0_adoption,"accepted A0 Root adoption");
  need(input.accepted_a0_adoption.record.computed_git_blob==="afb2e457def3104d8f6389b2df293dbbe2a4302f","fixed Root A0 adoption");
  const adoption=JSON.parse(input.accepted_a0_adoption.body);
  need(adoption.status==="ROOT_ADMITTED_TWO_FULL_ENDPOINTS_AFTER_GENUINE_NATIVE_AND_INDEPENDENT_REVIEW","accepted A0 scope");
  need(adoption.source.computed_git_blob===parentPins.accepted_twelfth_exclusion,"accepted nongrowth source");
  need(adoption.audit.computed_git_blob===parentPins.accepted_twelfth_exclusion_audit,"accepted nongrowth audit");
  auth(input.inverse,"whole inverse");
  const inv=JSON.parse(input.inverse.body);
  need(inv.pairs.length===4,"four complete creation inverse pairs");
  for(const pair of inv.pairs){
    need(pair.before===null,"creation before is absent "+pair.role);
    need(pair.path===input.selected[pair.role].path,"inverse path "+pair.role);
    auth(pair.after,"inverse after "+pair.role);
    need(pair.after.body===input.selected[pair.role].body,"inverse complete after "+pair.role);
  }
  need(inv.accepted_sources_unchanged.length===6,"six literal accepted donor bodies retained");
  for(let i=0;i<inv.accepted_sources_unchanged.length;i++)auth(inv.accepted_sources_unchanged[i],"unchanged donor "+i);
  const core=input.selected.core.body,actual=input.selected.actual.body;
  need(core.match(/^import .+$/gm).join("\n")==="import P196.Foundations.LychrelDigitSums","core imports only accepted Foundation");
  need(actual.match(/^import .+$/gm).join("\n")==="import P196.Direct196Overflow.AZeroTwelfthGrowingRayExclusion\nimport P196.Direct196Overflow.AZeroThirteenthIncomingCore","actual exact two imports");
  need(input.endpoints.length===5,"five full endpoints");
  need(eq(input.endpoints.map(e=>e.explicit_arguments),[8,8,0,14,12]),"full explicit argument counts");
  need(input.endpoints.reduce((n,e)=>n+e.explicit_arguments,0)===42,"total42 explicit arguments");
  for(const e of input.endpoints){
    const leaf=e.name.split(".").pop();
    const body=input.selected[e.source_role].body,audit=input.selected["audit_"+e.source_role].body;
    const start=body.indexOf("theorem "+leaf),end=body.indexOf(" := by",start);
    need(start>=0&&end>start&&body.slice(start,end)===e.header,"whole source header "+leaf);
    need(audit.includes(e.header.replace("theorem "+leaf,"example")+" := by"),"same whole audit type "+leaf);
    need(audit.includes("exact "+e.name+(e.arguments?"\n    "+e.arguments:"")),"full caller "+leaf);
    need(body.includes("#print axioms "+leaf)&&audit.includes("#print axioms "+e.name),"source and imported audit queries "+leaf);
  }
  need(!/\bomega\b/.test(core.slice(core.indexOf("\ntheorem incoming_two_four_seventeen"))),"all core arithmetic tactics confined to private scalar helpers");
  need(!/\bomega\b/.test(actual.slice(actual.indexOf("\ntheorem late_actual_thirteenth_from_twelfth"))),"actual public proofs do not run ambient arithmetic tactics");
  need(actual.includes("(hAge : 107 ≤ s) (hT : TwelfthFront s J v p r z u a b U V W)")&&actual.includes("(hAge : 107 ≤ s) (hE : EleventhFront s J v p r z u a U V)"),"both actual full age guards explicit");
  need(actual.includes("late_age : 107 ≤ s")&&actual.includes("twelfth : TwelfthFront s J v p r z u a b U V W"),"same original front and age retained");
  need(actual.includes("twelfth_nongrowing : carry (columnSum b W) W = 0")&&actual.includes("twelfth_same_width : W = V"),"accepted nongrowth and exact width retained");
  need(actual.includes("actual_previous_rows (s - 5) W b hSelect hTarget"),"single SAME-b predecessor selection");
  need((actual.match(/actual_previous_rows \(s - 5\)/g)||[]).length===1,"predecessor is not reselected");
  need(actual.includes("Canonical (orbit 196 (s - 7)) c K")&&actual.includes("(s - 7) K c hCanonical hLate"),"same canonical epoch and invariant epoch");
  need(actual.includes("twelfth_front_nongrowing s J v p r z u a b U V W hT"),"accepted exclusion theorem reused");
  need(actual.includes("canonical_unique hd hCanonical"),"same selected witness uniqueness");
  need(actual.includes("hNoJoin hEnd")&&actual.includes("hYesJoin hEnd"),"complete original emitted-digit joins retained");
  need(actual.includes("thirteenth_columns : ∀ i, i < W →")&&actual.includes("thirteenth_width : nextWidth (columnSum c K) K = W"),"whole column and width joins retained");
  need(actual.includes("third reflected carry in the growing arm remains unconstrained"),"unforced reflected port is not fixed");
  need(input.ownership.age_guard_origin==="EXPLICIT_NEW_THEOREM_PREMISE_NOT_INFERRED_FROM_TWELFTHFRONT","guard qualification");
  need(input.ownership.before_draft_queries.length===2,"ownership queries preserved");
  for(const[k,v]of Object.entries(input.execution))need(v===0,"no execution "+k);
  need(input.dependencies.word_code.body.includes("w.foldl (fun a d => 19 * a + d) 1"),"literal base19 wordCode");
  need(input.dependencies.lookup_definition.body.includes("cond (Nat.blt c k) (lookupC l c)"),"literal tree traversal");
  const defs={},parsed={};
  for(const role of["tree0","tree1","tree"])
    for(const m of input.dependencies[role].body.matchAll(/def (leaf\d+|fset) : CodeTree := ([\s\S]*?)(?=\n\n|$)/g))defs[m[1]]=m[2];
  function tree(name){
    if(Object.prototype.hasOwnProperty.call(parsed,name))return parsed[name];
    if(!Object.prototype.hasOwnProperty.call(defs,name))throw Error("missing tree "+name);
    const ts=defs[name].match(/\.node|\.empty|leaf\d+|\(|\)|\d+/g);let j=0;
    function read(){
      const t=ts[j++];
      if(t==="("){const n=read();if(ts[j++]!==")")throw Error("tree close");return n;}
      if(t===".empty")return null;
      if(t===".node"){const key=Number(ts[j++]),rank=Number(ts[j++]);return{key,rank,left:read(),right:read()};}
      if(/^leaf\d+$/.test(t))return tree(t);
      throw Error("tree token");
    }
    const r=read();if(j!==ts.length)throw Error("tree trailing");parsed[name]=r;return r;
  }
  const root=tree("fset");
  function lookup(word){
    const key=word.reduce((a,d)=>19*a+d,1),trace=[];let node=root;
    while(node){trace.push(node.key);if(key===node.key)return{word,key,lookup:{some:node.rank},trace};node=key<node.key?node.left:node.right;}
    return{word,key,lookup:null,trace};
  }
  const words=[[2,4,17],[2,7,7],[1,2,8],[1,3,13],[11,5,2],[11,5,11],[11,14,2],[11,14,11]];
  const lookups=words.map(lookup),expectedPresent=[true,true,true,false,true,true,false,false];
  for(let i=0;i<words.length;i++)need((lookups[i].lookup!==null)===expectedPresent[i],"fixed tree membership "+words[i].join(","));
  need(eq(lookups,input.existing_tree_lookup.lookups),"whole source lookup traces reproduce");
  for(const word of[[1,3,13],[11,14,2],[11,14,11]])need(actual.includes("(wordCode ["+word.join(",")+"]) = none"),"explicit absent key Lean predicate "+word.join(","));
  const rowsA=[],rowsB=[];let combinations=0;
  for(let q0=0;q0<=18;q0++)for(let q1=0;q1<=18;q1++)for(let q2=0;q2<=18;q2++)for(let b3=0;b3<=1;b3++){
    combinations++;
    const l1=Math.floor(q0/10),l2=Math.floor((q1+l1)/10),l3=Math.floor((q2+l2)/10);
    const b2=Math.floor((q2+b3)/10),b1=Math.floor((q1+b2)/10),end=Math.floor((q0+b1)/10);
    const target=end===0
      ?[2*q0+b1-10*l1,2*q1+l1+b2-10*(l2+b1),2*q2+l2+b3-10*(l3+b2)]
      :[q0+1-10*l1,q1+q0+l1+b1-10*(l2+1),q2+q1+l2+b2-10*(l3+b1)];
    const row={q:[q0,q1,q2],end,low:[l1,l2,l3],back:[b1,b2,b3]};
    if(eq(target,[2,4,17]))rowsA.push(row);
    if(eq(target,[2,7,7]))rowsB.push(row);
  }
  need(combinations===19*19*19*2,"bounded local arithmetic domain13718");
  need(rowsA.length===1&&eq(rowsA[0],{q:[1,2,8],end:0,low:[0,0,0],back:[0,0,1]}),"complete two-four-seventeen local inverse");
  need(rowsB.length===9,"complete two-seven-sevens has9 port rows");
  for(const r of rowsB){
    const ng=r.end===0&&eq(r,{q:[1,3,13],end:0,low:[0,0,1],back:[0,1,1]});
    const grow=r.end===1&&r.q[0]===11&&r.low[0]===1&&
      ((r.q[1]===5&&r.low[1]===0&&r.back[0]===0)||(r.q[1]===14&&r.low[1]===1&&r.back[0]===1))&&
      ((r.q[2]===2&&r.low[2]===0&&r.back[1]===0)||(r.q[2]===11&&r.low[2]===1&&r.back[1]===1));
    need(ng||grow,"raw correlated port row "+JSON.stringify(r));
  }
  const surviving=[...rowsA,...rowsB].filter(r=>lookup(r.q).lookup!==null);
  need(surviving.length===5,"five surviving exact port rows including free last bit");
  const prefixes=[...new Set(surviving.map(r=>r.q.join(",")))].sort();
  need(eq(prefixes,["1,2,8","11,5,11","11,5,2"].sort()),"exact three late surviving prefixes");
  return{
    schema:"p196-a0-thirteenth-incoming-source-checks-v1",
    status:"SOURCE_DATA_INVERSE_MATCHED_UNCOMPILED",
    selected:Object.fromEntries(Object.entries(input.selected).map(([k,v])=>[k,v.record])),
    full_endpoints:5,explicit_arguments:42,
    fixed_tree_lookups:lookups,
    finite_arithmetic:{domain:"q0,q1,q2 in0..18; third reflected carry in0..1; other six carry values follow the exact quotient transitions",combinations,rows_two_four_seventeen:rowsA,rows_two_seven_seven:rowsB,surviving_rows:surviving},
    theorem_scope:"SAME retained TwelfthFront, explicit107≤s, one predecessor at s−7, original digits/width/canonical uniqueness retained",
    qualification:"This is a source/data consistency check, not Lean compilation or native theorem acceptance. Present invariant keys do not assert occurrence; unconfirmed downstream ownership or an existing caller age proof is not inferred.",
    execution:input.execution,checks,check_count:checks.length
  };
}
