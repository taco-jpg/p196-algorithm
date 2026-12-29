function buildSevenThreeBits(inputs){
  const H = function(raw){const utf8=(function(s){let n=0;for(const ch of s){const c=ch.codePointAt(0);n+=c<128?1:c<2048?2:c<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const ch of s){let c=ch.codePointAt(0);if(c>=55296&&c<=57343)c=65533;if(c<128)a[i++]=c;else if(c<2048){a[i++]=192|(c>>>6);a[i++]=128|(c&63);}else if(c<65536){a[i++]=224|(c>>>12);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}else{a[i++]=240|(c>>>18);a[i++]=128|((c>>>12)&63);a[i++]=128|((c>>>6)&63);a[i++]=128|(c&63);}}return a;}),sha1=(function(bytes){
 const n=bytes.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(bytes);a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(i*8))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(i*8))&255;
 let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const rol=(x,k)=>(x<<k)|(x>>>(32-k));
 for(let off=0;off<a.length;off+=64){const w=new Array(80);for(let i=0;i<16;i++)w[i]=((a[off+i*4]<<24)|(a[off+i*4+1]<<16)|(a[off+i*4+2]<<8)|a[off+i*4+3])>>>0;for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;let[h0,h1,h2,h3,h4]=H;for(let i=0;i<80;i++){let f,k;if(i<20){f=(h1&h2)|(~h1&h3);k=0x5a827999;}else if(i<40){f=h1^h2^h3;k=0x6ed9eba1;}else if(i<60){f=(h1&h2)|(h1&h3)|(h2&h3);k=0x8f1bbcdc;}else{f=h1^h2^h3;k=0xca62c1d6;}const t=(rol(h0,5)+f+h4+k+w[i])>>>0;h4=h3;h3=h2;h2=rol(h1,30)>>>0;h1=h0;h0=t;}H=H.map((x,i)=>(x+[h0,h1,h2,h3,h4][i])>>>0);}
 return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}),sha256=(function sha256(s){const n=s.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(s);const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];a[n]=128;const hi=Math.floor(n*8/4294967296),lo=(n*8)>>>0;for(let i=3;i>=0;i--)a[a.length-8+3-i]=(hi>>>(8*i))&255;for(let i=3;i>=0;i--)a[a.length-4+3-i]=(lo>>>(8*i))&255;const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=[];for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3])>>>0;for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[i-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let [a0,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0,t2=((rr(a0,2)^rr(a0,13)^rr(a0,22))+((a0&b)^(a0&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a0;a0=(t1+t2)>>>0;}H=H.map((v,i)=>(v+[a0,b,c,d,e,f,g,h][i])>>>0);}return H.map(x=>x.toString(16).padStart(8,"0")).join("");});const b=utf8(raw),h=utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:sha1(all),sha256:sha256(b),bytes:b.length};};
  const j=x=>JSON.stringify(x,null,2)+"\n";
  const checks=[];
  const eq=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
  function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);}
  const imports=s=>Array.from(s.matchAll(/^import\s+(\S+)/gm)).map(m=>m[1]);
  for(const [r,v]of Object.entries(inputs))check("input:"+r,eq(H(v.raw),v.pin),v.pin);
  function declarations(raw){
    const lines=raw.split("\n"),out=[],scopes=[];let offset=0,block=0;
    for(let i=0;i<lines.length;i++){
      const line=lines[i];const wasBlock=block;
      for(const m of line.matchAll(/\/-|-\/|--/g)){if(m[0]==="--"&&block===0)break;if(m[0]==="/-")block++;else if(m[0]==="-/"&&block>0)block--;}
      if(wasBlock===0&&!line.startsWith("--")&&!line.startsWith("/-")){
        let m=line.match(/^(namespace|section)(?:\s+(\S+))?/);
        if(m)scopes.push({kind:m[1],name:m[2]||""});
        m=line.match(/^end(?:\s+(\S+))?\s*$/);
        if(m){if(!m[1])scopes.pop();else{let k=scopes.length-1;while(k>=0&&scopes[k].name!==m[1]&&!scopes[k].name.endsWith("."+m[1]))k--;if(k>=0)scopes.splice(k);}}
        m=line.match(/^(?:(private|protected)\s+)?(theorem|lemma|def|structure|inductive)\s+([^\s(:]+)/);
        if(m){
          let k=i+1;
          while(k<lines.length){const s=lines[k];if(s&&/^\S/.test(s)&&!s.startsWith("|"))break;k++;}
          const body=lines.slice(i,k).join("\n").trimEnd();
          const eq=body.indexOf(":=");
          const cases=body.search(/\n\s*\|/);
          const boundary=eq>=0?eq:cases>=0?cases:body.length;
          const header=body.slice(0,boundary).trimEnd();
          const ns=scopes.filter(s=>s.kind==="namespace").map(s=>s.name).filter(Boolean).join(".");
          out.push({name:m[3],qualified_name:ns?ns+"."+m[3]:m[3],kind:m[2],visibility:m[1]||"public",start_utf16:offset,end_utf16:offset+body.length,line:i+1,header,complete_declaration:body,pin:H(body),header_pin:H(header),header_boundary:eq>=0?"before := ":cases>=0?"before first equation or constructor":"declaration end"});
        }
      }
      offset+=line.length+1;
    }
    return out;
  }

  const roles=["balances_source","growingRestriction_source","bitRestriction_source","history_source"];
  const expected=[[8,5],[3,1],[3,1],[5,4]];
  const sources=roles.map((role,i)=>{
    const s=inputs[role],ds=declarations(s.raw),ps=Array.from(s.raw.matchAll(/^#print axioms\s+(\S+)$/gm)).map(m=>m[1]);
    check("new-declaration-count:"+role,ds.length===expected[i][0],ds.length);
    check("new-endpoint-count:"+role,ps.length===expected[i][1],ps.length);
    check("complete-ordered-prints:"+role,JSON.stringify(ps)===JSON.stringify(ds.filter(d=>d.visibility==="public"&&d.kind==="theorem").map(d=>d.name)));
    check("no-placeholder:"+role,!/\b(?:sorry|admit|native_decide)\b/.test(s.raw)&&!/^axiom\s/m.test(s.raw));
    for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 20000","set_option maxHeartbeats 4000000"])check("source-option:"+role+":"+option,s.raw.includes(option));
    for(const d of ds)check("new-complete-region:"+role+":"+d.name,s.raw.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
    return{role,module:s.module,source:s.pin,complete_source:s.raw,imports:imports(s.raw),declarations:ds,ordered_endpoints:ps.map(n=>"Actual196TwoFourteenOuterOneZero."+n),native_status:"SOURCE_ONLY_UNEXECUTED",independent_peer_status:"PENDING"};
  });
  const sourceMap=new Map(Object.values(inputs).filter(x=>x.module&&typeof x.raw==="string").map(x=>[x.module,x]));
  const parent=JSON.parse(inputs.parent_contract.raw),docMap=new Map();
  function addDoc(role,module,raw,pin,selected){
    check("full-defining-source:"+module,eq(H(raw),pin));
    let old=docMap.get(module);
    if(old){check("same-defining-document:"+module,old.complete_source===raw&&eq(old.source,pin));}
    else{old={role,module,source:pin,complete_source:raw,selected:[]};docMap.set(module,old);}
    for(const d of selected){
      check("complete-defining-span:"+module+":"+d.qualified_name,raw.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
      const prior=old.selected.find(x=>x.qualified_name===d.qualified_name&&x.pin.blob===d.pin.blob);
      if(prior)check("same-defining-span-record:"+module+":"+d.qualified_name,JSON.stringify(prior)===JSON.stringify(d));
      else old.selected.push(d);
    }
  }
  for(const d of parent.complete_defining_documents)addDoc(d.role,d.module,d.complete_source,d.source,d.selected);
  for(const s of parent.sources)addDoc("closed_parent_source",s.module,s.complete_source,s.source,s.declarations);
  const extraWanted={
    foundation:["orbit","reflected","carry_bounded"],
    zero_return_structure:["forward_head_gt_ten_nongrowing"],
    growing_restriction:["growing_output_bounds"],
    slice01:["actual_one_large_impossible"],
    high_first_history:["FiveFamilyHighFirstHistory","actual_five_family_high_first_history","five_family_high_first_history_preserves"],
    original_actual:["FiveFamilyActualHistory","actual_five_family_history"],
    stable_growing:["actual_five_family_previous","actual_two_family_previous"]
  };
  for(const [role,names]of Object.entries(extraWanted)){
    const s=inputs[role],ds=declarations(s.raw).filter(d=>names.includes(d.name));
    for(const n of names)check("direct-defining-name:"+role+":"+n,ds.some(d=>d.name===n));
    addDoc(role,s.module,s.raw,s.pin,ds);
  }
  for(const s of sources)addDoc(s.role,s.module,s.complete_source,s.source,s.declarations);
  for(const d of parent.complete_defining_documents){
    const current=docMap.get(d.module);
    for(const old of d.selected)check("inherited-span-preserved:"+d.module+":"+old.qualified_name,current.selected.some(x=>JSON.stringify(x)===JSON.stringify(old)));
  }
  const frozen=JSON.parse(inputs.frozen_graph.raw),map=new Map(frozen.rows.map(r=>[r.module,r]));
  const nativeBindings=[];
  const nativeSpecs=[
    ["root003Index",JSON.parse(inputs.root003Index.raw).rows.filter(r=>r.key==="construction-stable-actual")],
    ["root004Index",JSON.parse(inputs.root004Index.raw).filter(r=>r.key.startsWith("construction-"))],
    ["root007Index",JSON.parse(inputs.root007Index.raw).filter(r=>r.key.startsWith("construction-"))]
  ];
  for(const [indexRole,rows]of nativeSpecs)for(const row of rows){
    const src=sourceMap.get(row.module);check("closed-parent-complete-source:"+row.module,!!src&&eq(src.pin,row.source));
    const resultRec=inputs["native_result_"+row.key],result=JSON.parse(resultRec.raw);
    check("closed-parent-result-pin:"+row.module,eq(resultRec.pin,row.result));
    check("closed-parent-full-pass:"+row.module,result.status==="PASSED"&&result.stages.length===3&&result.stages.every(s=>s.status==="passed"&&s.exit_code===0));
    check("closed-parent-target-source:"+row.module,result.target.module===row.module&&eq(result.target.source,row.source));
    check("closed-parent-raw-object:"+row.module,eq(result.object,row.object));
    check("closed-parent-imports:"+row.module,JSON.stringify(result.target.imports)===JSON.stringify(imports(src.raw)));
    check("closed-parent-ordered-audits:"+row.module,JSON.stringify(result.target.endpoints)===JSON.stringify(declarations(src.raw).filter(d=>d.visibility==="public"&&d.kind==="theorem").map(d=>d.qualified_name)));
    check("closed-parent-same-object:"+row.module,result.same_object_unchanged===true&&result.input_files_unchanged===true&&result.terminal_identity_errors.length===0);
    const binding={module:row.module,source:row.source,object:row.object,index:inputs[indexRole].pin,result:row.result,transport:{pin:row.opaque,codec:row.codec},authority:"Root original hosted strict/replay/imported audit; metadata joined without rerun"};
    nativeBindings.push(binding);
    if(map.has(row.module)){
      const old=map.get(row.module);check("prior-full-pair-identical:"+row.module,eq(old.source,row.source)&&eq(old.object,row.object));
    }else map.set(row.module,{module:row.module,source:row.source,object:row.object,imports:imports(src.raw),authority:binding});
  }
  for(const s of sources)map.set(s.module,{module:s.module,source:s.source,object:null,imports:s.imports,authority:{status:"NEW_SOURCE_ONLY_UNEXECUTED",owner:"/root/construction"}});
  function close(root){
    const seen=new Set(),active=new Set(),rows=[],project=[],std=[];
    function visit(m){
      if(seen.has(m))return;
      check("acyclic:"+root+":"+m,!active.has(m));
      const r=map.get(m);check("complete-import-node:"+root+":"+m,!!r);
      active.add(m);
      for(const k of r.imports){if(k.startsWith("P196.")){visit(k);project.push([m,k]);}else std.push([m,k]);}
      active.delete(m);seen.add(m);rows.push(r);
    }
    visit(root);
    for(const r of rows){const old=frozen.rows.find(x=>x.module===r.module);if(old)check("frozen-parent-whole-record:"+root+":"+r.module,JSON.stringify(old)===JSON.stringify(r));}
    return{root,rows,topological_order:rows.map(r=>r.module),project_edges:project,standard_edges:std,counts:{all_nodes:rows.length,accepted_object_pairs:rows.filter(r=>r.object).length,new_pending_sources:rows.filter(r=>!r.object).length,project_edges:project.length,standard_edges:std.length}};
  }
  const closures=sources.map(s=>close(s.module));
  const docs=[...docMap.values()];
  for(const d of docs){const r=map.get(d.module);check("current-api-source-binding:"+d.module,!!r&&eq(r.source,d.source));}

  const p=JSON.parse(inputs.preparation.raw);
  const prep=p.scalar_normalization;
  let forward=prep.original.raw;
  for(const [i,e]of prep.edits.entries()){
    check("static-normalization-site:"+i,forward.split(e.before).length===2);
    forward=forward.replace(e.before,e.after);
  }
  check("static-whole-forward",forward===prep.current.raw&&forward===inputs.balances_source.raw);
  let reverse=prep.current.raw;
  for(const [i,e]of [...prep.edits].reverse().entries()){
    check("static-reverse-site:"+i,reverse.split(e.after).length===2);
    reverse=reverse.replace(e.after,e.before);
  }
  check("static-whole-reverse",reverse===prep.original.raw);
  check("static-public-contracts-unchanged",JSON.stringify(declarations(prep.original.raw).map(d=>d.header))===JSON.stringify(declarations(prep.current.raw).map(d=>d.header)));
  check("static-prints-unchanged",JSON.stringify(prep.original.raw.match(/^#print axioms .+$/gm))===JSON.stringify(prep.current.raw.match(/^#print axioms .+$/gm)));
  const hist=p.history_definition;
  check("history-parent-identity",eq(hist.original_source,inputs.high_first_history.pin));
  check("history-original-whole-definition",inputs.high_first_history.raw.includes(hist.original_complete_definition)&&eq(H(hist.original_complete_definition),hist.original_definition_pin));
  check("history-current-whole-definition",inputs.history_source.raw.includes(hist.current_complete_definition)&&eq(H(hist.current_complete_definition),hist.current_definition_pin));
  const suffix=" ∧\n      (p = 1 → a = 1 → c = 0)";
  const reversed=hist.current_complete_definition.replace("def FiveFamilyPoneHighZeroHistory","def FiveFamilyHighFirstHistory");
  check("history-only-appended-condition",reversed===hist.original_complete_definition+suffix);
  check("history-entire-reverse-projection",reversed.slice(0,-suffix.length)===hist.original_complete_definition);
  const makePorts=eval("("+p.fixed_ports_text_template.function_text+")");
  const portText=p.fixed_ports_text_template.header+p.fixed_ports_text_template.specs.map(s=>makePorts(s.name,s.source,s.image,s.lower,s.reverse)).join("");
  check("two-complete-fixed-port-texts",inputs.bitRestriction_source.raw.startsWith(portText));
  const witness=p.scalar_peer_exchange;
  for(const [i,f]of witness.author_frames.entries()){
    check("supplied-forward-carry:"+i,Math.floor((f.previous+f.reverse)/10)===f.upper);
    const emitted=(f.next+f.lower)%10+(f.previous+f.reverse)%10;
    check("supplied-forward-output:"+i,emitted===[12,14,15][i]);
    if(i+1<witness.author_frames.length){
      const n=witness.author_frames[i+1];
      check("same-constructor-next:"+i,n.previous===f.next&&n.lower===Math.floor((f.next+f.lower)/10)&&n.upper===f.reverse);
    }
  }
  check("supplied-terminal-carry",Math.floor((9+1)/10)===1);
  check("withdrawn-scalar-objection-preserved",witness.prior_peer_objection.status==="RETRACTED_BEFORE_SOURCE_OR_NATIVE_WORK");
  const notes=[
    ["five_family_fourteen_two_one_nongrowing_source","Four exact nongrowing constructors give [7,1+4u,10u+5v,10(1-v)+(3+5c+9r-u)/2]. The last target is 3,8,12 or17, so the reused interior uniqueness hypotheses exclude9 legitimately."],
    ["five_family_seven_small_nongrowing_source","The SAME source becomes [3,10+2u,9+5u+3v,10(1-v)+(10(1-v)+D-1)/2]. Direct bounded port equations retain the third emitted zero and the fourth emitted eighteen; no nine ambiguity is suppressed."],
    ["five_family_seven_small_growing_impossible","The first growing tail output is at least six from outer source16, whereas 1+4u is at most five."],
    ["five_family_seven_small_forward_nongrowing","Use the accepted exact head-seven mode adapter with explicit four-column length normalization."],
    ["five_family_three_ten_twelve_nongrowing_front","The same first two NG constructors yield exact source [1,15+u,...], retaining the remaining tail."],
    ["five_family_twelve_growing_eighteen","Output12 after growing head3 forces source18 using its next reverse carry, excluding the superficially equal low-digit source8."],
    ["five_family_five_plus_high_balance","Output at least15 with previous source5+9p forces exactly15,p0,z1,source9 and terminal reverse1. The source-nine reverse boundary is explicit."],
    ["five_family_three_ten_twelve_growing_source","For u0, v0 contradicts fourth>=15 via upper12 and v1 contradicts fourth<=3 via lower4. For u1, v1 contradicts lower7. The surviving u1,v0 case has exact E15 and tail[18,5,9], with all next reverse equations used."],
    ["five_family_three_twelve_fourteen_growing_ports","Derive lower[1,1,0,0], reverse[1,0,1,1] on the SAME [12,18,5,9] source using actual folded emissions and the terminal transition."],
    ["five_family_twelve_eighteen_five_nine_width","Reflection excludes widths4,5,6; the odd central coefficient9 excludes7; at8 the two actual carry4 indices coincide but have values0 and1. Thus width>=9 without a new age premise."],
    ["actual_five_family_three_ten_twelve_growing_source","Use the supplied actual row's genuine predecessor. Its NG arm reaches accepted actual head1/second>=11 obstruction at positive time derived from width. Its G arm returns the exact canonical source, pointwise map, time, width and complete carry frame."],
    ["five_family_fourteen_eleven_one_nongrowing_ports","On SAME source[7,5,10,11], actual lower[0,0,1,1] and reverse[0,1,1,0] emit[14,11,1,3]."],
    ["five_family_seven_five_ten_nongrowing_ports","On SAME source[3,12,14,15], actual lower[0,1,1,1] and reverse[1,1,1,0] emit[7,5,10,11]."],
    ["actual_five_family_fourteen_two_one_restriction","The two genuine NG rows retain exact fourth formula D and E. The growing restriction forces u1,v0,E15, hence D<=2 and original c=r=0. All three predecessors, full maps, original terminal m and exact actual port frames are returned."],
    ["actual_five_family_pone_high_first_terminal_zero","Apply the closed PoneHighAncestry to the supplied actual source, then apply the new restriction to its SAME f/J witness. Only b=c=0 is concluded; the original source carry frame is returned unchanged."],
    ["FiveFamilyPoneHighZeroHistory","The entire prior HighFirstHistory definition is copied with only the predicate name changed and the conditional p1,a1=>c0 appended inside its existing witness scope."],
    ["refine_five_family_pone_high_zero_history","Reuse every supplied f/g/h witness and all old fields. Apply the new conditional only to the retained h/M row; all other p/e/a arms remain."],
    ["five_family_pone_high_zero_history_preserves","Exact reverse projection returns every field and all original witnesses of HighFirstHistory."],
    ["actual_five_family_pone_high_zero_history","Compose the existing actual history and the new same-witness refiner; original width and age premises are unchanged."]
  ].map(([name,scope])=>({name,scope,status:"AUTHOR_COMPLETE_SOURCE_READING_NATIVE_AND_PEER_PENDING"}));
  for(const s of sources)for(const d of s.declarations)check("complete-declaration-disposition:"+d.name,notes.some(n=>n.name===d.name));
  const patterns=["[12,18,5,9]","actual_five_family_fourteen_two_one_restriction","FiveFamilyPoneHighZeroHistory"];
  const oldDocs=docs.filter(d=>!sources.some(s=>s.module===d.module));
  const matches=oldDocs.flatMap(d=>patterns.filter(x=>d.complete_source.includes(x)).map(pattern=>({module:d.module,pattern})));
  const contract={schema:"p196.seven-three-bits.complete-source-api.v1",owner:"/root/construction",sources,complete_defining_documents:docs,counts:{new_declarations:sources.reduce((n,s)=>n+s.declarations.length,0),new_public_endpoints:sources.reduce((n,s)=>n+s.ordered_endpoints.length,0),defining_documents:docs.length,selected_spans:docs.reduce((n,d)=>n+d.selected.length,0)},inherited_contract:inputs.parent_contract.pin,qualification:"Complete defining texts and equation/constructor-aware spans; inherited records retained. New sources are unexecuted; existing native parent receipts are joined without any rerun.",standard_interfaces:["Nat.mod_lt","Nat.sub_sub","Nat.le_refl","Nat.reduceAdd","Nat.reduceMul","List.getD","congrArg","Lean omega/simp/rw/elimination"]};
  const closure={schema:"p196.seven-three-bits.current-complete-closure.v1",frozen_base:inputs.frozen_graph.pin,closures,current_native_bindings:nativeBindings,historical_frozen_records_unchanged:true,new_pending_roots:sources.map(s=>s.module),native_or_codec_invocations:0};
  const preservation={schema:"p196.seven-three-bits.complete-history-preservation.v1",preparation:p,source_text_directions:{scalar_forward:true,scalar_reverse:true,history_forward:true,history_reverse:true,two_complete_port_templates:true},prior_observed_failure_preserved:true,old_unknown_attempts_reclassified:false};
  const math={schema:"p196.seven-three-bits.complete-dispositions.v1",declarations:notes,dedup:{scope:"Only complete retained defining documents; no global repository absence claim.",patterns,matches,prior_context:p.dedup},actual_chain:{input:"[14,2+9u,1+9v,3+5c+9r]",restriction:"u=1,v=0,c=0,r=0; original terminal m retained",first:{time:"t-1",width:"K=L",mode:0,prefix:[7,5,10,11],lower:[0,0,1,1],reverse:[0,1,1,0]},second:{time:"t-2",width:"J=K",mode:0,prefix:[3,12,14,15],lower:[0,1,1,1],reverse:[1,1,1,0]},third:{time:"t-3",width:"M+1=J, M>=9",mode:1,prefix:[12,18,5,9],lower:[1,1,0,0],reverse:[1,0,1,1]}},original_history_append_only:"p=1 and a=1 imply c=0",no_extra_original_age:true,unrelated_arms_retained:true,whole196_resolution:false,no_inverse_census:true,supplied_forward_checks:witness};
  const audit={schema:"p196.seven-three-bits.author-data.v1",status:"PASS_SOURCE_METADATA_ONLY",total:checks.length,failed:checks.filter(c=>!c.pass),checks,native_invocations:0,checker_invocations:0,object_decodes:0,object_encodes:0,ref_changes:0};
  return{"source-contract.json":j(contract),"dependency-closure.json":j(closure),"history-preservation.json":j(preservation),"mathematical-dispositions.json":j(math),"author-data-audit.json":j(audit)};
}
