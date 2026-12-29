function buildSevenThree(inputs){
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
  const roles=["obstruction_source","growing_source","ancestry_source"];
  const expected=[[6,5],[4,3],[3,2]];
  const sources=roles.map((role,i)=>{
    const s=inputs[role],ds=declarations(s.raw),ps=Array.from(s.raw.matchAll(/^#print axioms\s+(\S+)$/gm)).map(m=>m[1]);
    check("declaration-count:"+role,ds.length===expected[i][0],ds.length);
    const pubs=ds.filter(d=>d.visibility==="public"&&d.kind==="theorem");
    check("endpoint-count:"+role,ps.length===expected[i][1],ps.length);
    check("complete-ordered-prints:"+role,JSON.stringify(ps)===JSON.stringify(pubs.map(d=>d.name)));
    check("no-proof-placeholder:"+role,!/\b(?:sorry|admit)\b/.test(s.raw)&&!/^axiom\s/m.test(s.raw));
    for(const d of ds)check("source-region:"+role+":"+d.name,s.raw.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
    return{role,module:s.module,source:s.pin,complete_source:s.raw,imports:imports(s.raw),declarations:ds,ordered_endpoints:ps.map(n=>"Actual196TwoFourteenOuterOneZero."+n),native_status:"NOT_EXECUTED",peer_status:"PENDING"};
  });
  const wanted={
    foundation:["carry","columnSum","Canonical","canonical_admissible","Admissible","nextWidth","folded_emission_no_overflow","folded_emission_overflow","folded_delay_update","folded_carry_transition"],
    actual_prefix:["wordPrefix","segment","actual_overflowTail"],
    prefix_inverse:["carry","lowDigit","NoOverflow","OverflowTail","OverflowTail.outer_carry"],
    zero_return_structure:["nongrowing_uncons","overflow_uncons","nongrowing_prefix","actual_nongrowing_four_relation","short_forward_nongrowing","image_four","growing_four_frame","actual_width_four_positive"],
    nongrowing_uniqueness:["nongrowing_inverse_unique","nine_zero_ports"],
    growing_restriction:["growing_source_balance"],
    low_four_mode:["actual_head_one_growing_predecessor"],
    previous_columns:["previous_columns"],
    nine_sixteen_continuation:["NineSixteenContinuationPorts"],
    high_first_restriction:["five_family_ten_large_second_nongrowing","actual_five_family_high_first_restrictions"],
    fixed_source_next:["zero_low_one_high_zero_impossible"]
  };
  const docs=[];
  for(const [role,ns]of Object.entries(wanted)){
    const s=inputs[role],ds=declarations(s.raw).filter(d=>ns.includes(d.name));
    for(const n of ns)check("defining-name:"+role+":"+n,ds.some(d=>d.name===n));
    for(const d of ds)check("defining-region:"+role+":"+d.name,s.raw.slice(d.start_utf16,d.end_utf16)===d.complete_declaration);
    docs.push({role,module:s.module,source:s.pin,complete_source:s.raw,selected:ds});
  }
  const frozen=JSON.parse(inputs.frozen_graph.raw),map=new Map(frozen.rows.map(r=>[r.module,r]));
  const adds=[inputs.high_first_restriction,...roles.map(r=>inputs[r])];
  for(const s of adds)map.set(s.module,{module:s.module,source:s.pin,object:null,imports:imports(s.raw),authority:{status:"SOURCE_ONLY_UNEXECUTED",owner:"/root/construction"}});
  function close(root){
    const seen=new Set(),active=new Set(),rows=[],project=[],std=[];
    function visit(m){if(seen.has(m))return;check("acyclic:"+root+":"+m,!active.has(m));const r=map.get(m);check("row-exists:"+root+":"+m,!!r);active.add(m);for(const k of r.imports){if(k.startsWith("P196.")){visit(k);project.push([m,k]);}else std.push([m,k]);}active.delete(m);seen.add(m);rows.push(r);}
    visit(root);
    for(const r of rows){const old=frozen.rows.find(o=>o.module===r.module);if(old)check("unchanged-parent:"+root+":"+r.module,JSON.stringify(old)===JSON.stringify(r));}
    return{root,rows,topological_order:rows.map(r=>r.module),project_edges:project,standard_edges:std,counts:{all_rows:rows.length,existing_object_identities:rows.filter(r=>r.object).length,pending_source_rows:rows.filter(r=>!r.object).length,project_edges:project.length,standard_edges:std.length}};
  }
  const closures=sources.map(s=>close(s.module));
  for(const d of docs){const r=map.get(d.module);check("document-current-source:"+d.module,!!r&&eq(r.source,d.source));}
  const hist=JSON.parse(inputs.preparation_history.raw);
  const prep=[];
  for(const [role,rec]of Object.entries(hist)){
    const edits=rec.edits||[rec.delta],old=rec.original.raw,current=rec.current.raw;
    let rebuilt=old;
    for(const [i,e]of edits.entries()){check("exact-preparation-site:"+role+":"+i,rebuilt.split(e.before).length===2);rebuilt=rebuilt.replace(e.before,e.after);}
    check("whole-preparation-forward:"+role,rebuilt===current);
    let reverted=current;
    for(const e of [...edits].reverse()){check("exact-preparation-reverse-site:"+role,reverted.split(e.after).length===2);reverted=reverted.replace(e.after,e.before);}
    check("whole-preparation-reverse:"+role,reverted===old);
    check("unchanged-public-headers:"+role,JSON.stringify(declarations(old).filter(d=>d.visibility==="public").map(d=>d.header))===JSON.stringify(declarations(current).filter(d=>d.visibility==="public").map(d=>d.header)));
    check("unchanged-prints:"+role,JSON.stringify(old.match(/^#print axioms .+$/gm))===JSON.stringify(current.match(/^#print axioms .+$/gm)));
    prep.push(rec);
  }
  const notes=[
    ["five_family_five_seven_three_nongrowing_source","Exact first three inverse interfaces; fourth target at least four makes the same source coefficient positive."],
    ["five_family_two_thirteen_growing_impossible","The growing head-two source has second output at most eleven, so output thirteen is impossible."],
    ["five_family_two_thirteen_eleven_nongrowing_source","Exact first three inverse interfaces; positive fourth output rules out source nine at lower/reverse ports one/one, leaving a fourth source at least ten."],
    ["five_family_one_six_fifteen_high_growing_impossible","Output fifteen forces the previous source bit zero, next reverse bit one and source coefficient nine. Its following delayed low digit is zero, so fourth output is at most nine."],
    ["actual_five_family_one_six_fifteen_high_impossible","Use the accepted LowFourStepMode head-one theorem on the supplied canonical row. Width five supplies all four genuine source columns."],
    ["actual_five_family_two_thirteen_eleven_positive_impossible","Forced NG on the same predecessor yields the preceding actual head-one obstruction. No added age premise."],
    ["five_family_five_seven_three_growing_source","Three symbolic interior balances with differences 2,1,3+5*c. The last difference is between three and eight; next reverse port is retained in its balancing premise."],
    ["five_family_five_seven_three_forward_growing_source","Use the actual four-column growing frame and restore source head fourteen to the exact same tail."],
    ["five_family_five_seven_three_growing_ports","All four lower carries, four reverse carries and terminal equation are derived from the same q and actual folded emissions; n is the actual carry at K-4."],
    ["actual_five_family_five_seven_three_growing_predecessor","The supplied actual row's genuine predecessor cannot be NG because its same source would be actual [2,13,11,u>0]. Return its G mode with all maps and ports."],
    ["five_family_ten_fourteen_six_nongrowing_source","Reuse the head-nine zero-port interface for c=0. For c=1, the terminal eighteen at upper zero forces source nine. Both c values remain."],
    ["five_family_ten_fourteen_six_nongrowing_ports","Actual intermediate lower carries are all zero; reverse carries are zero,zero,zero,1-c, with exact terminal equation."],
    ["actual_five_family_pone_high_first_ancestry","Only original b is forced zero. Original c/n and original carry frame are returned unchanged. SAME NG row occurs at t-1 with width L; SAME G row at t-2 has width J with J+1=L. New bits u/v/r/m remain distinct."]
  ].map(([name,scope])=>({name,scope,status:"AUTHOR_SOURCE_READING_NATIVE_AND_PEER_PENDING"}));
  for(const s of sources)for(const d of s.declarations)check("complete-math-disposition:"+d.name,notes.some(n=>n.name===d.name));
  const scans=docs.filter(d=>!["high_first_restriction"].includes(d.role));
  const patterns=["[5,7,3,4+5*c]","[2,13,11,u]","[1,6,15,v]","actual_five_family_pone_high_first_ancestry"];
  const matches=scans.flatMap(d=>patterns.filter(p=>d.complete_source.includes(p)).map(pattern=>({module:d.module,pattern})));
  const sourceContract={schema:"p196.five-family-seven-three.source-contract.v1",owner:"/root/construction",sources,complete_defining_documents:docs,counts:{new_declarations:13,new_public_endpoints:10,defining_documents:docs.length,selected_spans:docs.reduce((n,d)=>n+d.selected.length,0)},status:"SOURCE_ONLY_UNEXECUTED",standard_interfaces:["Nat.mod_lt","Nat.sub_sub","Nat.reduceAdd","Nat.reduceMul","Lean omega/simp/rw/elimination"]};
  const dependency={schema:"p196.five-family-seven-three.complete-closure.v1",frozen_parent_graph:inputs.frozen_graph.pin,closures,parent_qualification:JSON.parse(inputs.parent_qualification.raw),qualification:"Existing object identities are unchanged, not independently revalidated here. The prior HighFirstRestriction and all three current sources need their own native/peer gates.",accepted_parent_rebuilds:0,accepted_parent_replays:0,codecs:0};
  const preservation={schema:"p196.five-family-seven-three.preparation-preservation.v1",records:prep,classification:"STATIC_PREPUBLICATION_ONLY_NOT_COMPILER_FAILURE",new_source_or_header_redesign:false,original_unknown_runs_reclassified:false,current_source_pins:sources.map(s=>s.source)};
  const math={schema:"p196.five-family-seven-three.dispositions.v1",dispositions:notes,dedup:{scope:"Complete supplied defining documents only; this is not a global repository audit or finite inverse enumeration.",patterns,matches},same_history:{original_parameters:["b","c","n"],new_parameters:["u","v","r","m"],retained_original_frame:"NineSixteenContinuationPorts (columnSum d L) L 1 1 b c 1 b c n",first_step:{mode:0,time:"t-1",width:"K=L",prefix:"[5,7,3,4+5*c]",reverse_ports:"[0,0,0,1-c]"},second_step:{mode:1,time:"t-2",width:"J+1=K",prefix:"[14,2+9*u,1+9*v,3+5*c+9*r]",terminal_reverse:"m = actual carry at J-4"}},excluded_only:"Nongrowing incoming mode of the supplied [5,7,3,4+5*c] row, not that row itself.",no_extra_original_age:true,no_global_solution:true,forward_invariant_check:"No new A124W3 membership theorem is claimed; no finite inverse query or native diagnostic was run."};
  const audit={schema:"p196.five-family-seven-three.author-data.v1",status:"PASS_SOURCE_METADATA_ONLY",total:checks.length,failed:checks.filter(c=>!c.pass),checks,native_invocations:0,checker_invocations:0,encoded_objects:0,decoded_objects:0,ref_changes:0};
  return{"source-contract.json":j(sourceContract),"dependency-closure.json":j(dependency),"preparation-preservation.json":j(preservation),"source-dispositions.json":j(math),"author-data-audit.json":j(audit)};
}
