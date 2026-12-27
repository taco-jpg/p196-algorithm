function reviewActualOlderSixThirteenExclusion(input) {
 const U=eval("(function(){const sha256=function sha256Text(s) {\n const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}\n const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);\n const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];\n const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));\n for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}\n let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}\n return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,\"0\")).join(\"\")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}\n  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,\"0\")).join(\"\");}\n  function pin(s){const p=sha256(s);return {...p,git_blob:sha1(\"blob \"+p.bytes+\"\\0\"+s)};}\n  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}\n  function compact(s){return s.replace(/\\s+/g,\"\");}\n  function occurrences(s,t){return s.split(t).length-1;}\n  function replaceOne(scope,s,a,b){check(scope,\"unique patch origin \"+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}\n  function declarations(s) {\n    const matches=[...s.matchAll(/^(private\\s+)?(theorem|def)\\s+([A-Za-z0-9_'.]+)/gm)], out={};\n    for(let n=0;n<matches.length;n++){\n      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;\n      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;\n      const text=s.slice(start,end).trimEnd()+\"\\n\";let depth=0,eq=-1;\n      for(let i=m[0].length;i<text.length;i++){const c=text[i];if(\"([{\".includes(c))depth++;else if(\")]}\".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===\":=\"&&(m[2]===\"def\"||/^:=\\s*by\\b/.test(text.slice(i)))){eq=i;break;}}\n      if(eq<0)throw Error(\"No top-level assignment \"+m[3]);\n      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};\n    }return out;\n  }\n  function args(header,name){\n    let p=header.indexOf(name)+name.length,a=[];\n    while(p<header.length){while(/\\s/.test(header[p]||\"\"))p++;if(!\"({[\".includes(header[p]||\"\\0\"))break;const st=p,open=header[p],close={\"(\":\")\",\"{\":\"}\",\"[\":\"]\"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(\":\");if(colon<0)throw Error(\"Missing typed binder\");a.push(...inner.slice(0,colon).trim().split(/\\s+/));}\n    return a;\n  }\nreturn {declarations,pin,args};})()"),P=JSON.parse(input.packet_raw),checks=[];
 const compact=x=>{const s=JSON.stringify(x);return s.length>2600?{serialized_pin:U.pin(s),preview:s.slice(0,180)}:x;};
 const check=(id,pass,details)=>{checks.push({id,pass:!!pass,details});if(!pass)throw Error(id);};
 const eq=(id,a,b)=>check(id,JSON.stringify(a)===JSON.stringify(b),{actual:compact(a),expected:compact(b)});
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),norm=s=>s.replace(/\s+/g," ").trim();
 eq("whole-frozen-packet",U.pin(input.packet_raw),{bytes:812735,sha256:"b3faaf4c7b2da90a01e905274f2ba5a5d90c23c57c8257b10181d9e9d75bd25f",git_blob:"0e661edf0a25afea617c7698a9305f2eb366eb55"});
 const paths=Object.keys(P.files).sort();
 eq("exact27-member-count",paths.length,27);
 for(const path of paths)eq("whole-member:"+path,U.pin(P.files[path].content),pin(P.files[path]));
 const raw=path=>P.files[path].content,S=raw(P.source_file),A=raw(P.audit_file),M=JSON.parse(raw(P.metadata_file)),I=JSON.parse(raw("BUILD_INPUTS.json")),F=raw("context/Foundation.lean.txt");
 const PS=raw("original/OlderForks.lean.txt"),PA=raw("original/OlderForksFullAudit.lean.txt");
 const B=JSON.parse(raw("context/OlderSourceBinding.json")),R=JSON.parse(raw("context/OlderAcceptedRecord.json")),C=JSON.parse(raw("CONSTRUCTION.json"));
 const module="P196.Direct196Nongrowth.ActualElevenOlderSixThirteenExclusion",endpoint="actual196_older_six_thirteen_excluded",parentEndpoint="actual196_older_incoming_forks";
 const args=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"];
 const extra="(columnSum b B 4 = 13 → wordPrefix (columnSum c C) 5 ≠ [4,14,2,16,6])";
 eq("exact-current-source",U.pin(S),{bytes:12215,sha256:"1a4e5d8dc088f3b535d20d4f313d8966a2f86464450a46be81e03c6b7e8c7f0f",git_blob:"07b0712321d30e9610e841741ba00cccd6b0b5dd"});
 eq("exact-current-full-audit",U.pin(A),{bytes:9249,sha256:"5ec6a9e3ae13d8a0a822081ff4abe64322adbe53e613c0d182a01005d7558049",git_blob:"50761825dceb92380a30e5650f4882e73aa1399e"});
 eq("exact-parent-source",U.pin(PS),{bytes:11170,sha256:"f5a447f7b7cd7a8628e6599fef8043191b1441802826ad6fba9fb15e20786c46",git_blob:"d067bee0694afb3281454df90e9d1fd12998c798"});
 eq("exact-parent-retained-audit",U.pin(PA),{bytes:8776,sha256:"b6d4f12b893a52ba7cf8070e3c4edfddb6dbe54f3fe6c857abd1d596e35263b4",git_blob:"544c83be0e5faff0c2cfd0ec9901be190597a71a"});
 eq("Foundation-authority",U.pin(F),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"});
 eq("module-identities",[P.module,M.module,C.module],[module,module,module]);
 eq("exact-public-arity",[P.full_endpoint_count,P.public_argument_counts,M.full_endpoint_count,M.public_argument_counts],[1,[24],1,[24]]);
 eq("only-public-theorem",Array.from(S.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),[endpoint]);
 eq("exact-private-helpers",Array.from(S.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm),x=>x[1]),["canonical_next_columns","retained_fork_fourth","low_carries_from_prefixes"]);
 eq("only-three-semantic-imports",Array.from(S.matchAll(/^import (.+)$/gm),x=>x[1]),["P196.Direct196Nongrowth.ActualElevenOlderIncomingForks","P196.Direct196Nongrowth.OlderBranchSixthEighteen","P196.Direct196Nongrowth.NongrowingSixThirteenPrefix"]);
 eq("one-audit-import",Array.from(A.matchAll(/^import (.+)$/gm),x=>x[1]),[module]);
 function signature(s,name){
  const mark="theorem "+name,start=s.indexOf(mark);if(start<0)throw Error("missing declaration "+name);
  let d=0,colon=-1;
  for(let i=start+mark.length;i<s.length;i++){const c=s[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c===":"&&d===0){colon=i;break;}}
  if(colon<0)throw Error("top-level signature colon "+name);
  const proof=s.indexOf(" :=",colon);if(proof<0)throw Error("proof delimiter "+name);
  return {binder:s.slice(start+mark.length,colon),return_type:s.slice(colon+1,proof).trim(),header:s.slice(start,proof),proof};
 }
 const cs=signature(S,endpoint),ps=signature(PS,parentEndpoint);
 const auditStart=A.indexOf("\nexample\n")+1,ca=signature(A.slice(auditStart).replace(/^example/,"theorem audit"),"audit"),pa=signature(PA.replace(/^example/,"theorem audit"),"audit");
 eq("all-original-source-binder-bytes",cs.binder,ps.binder);
 eq("all-original-audit-binder-bytes",ca.binder,pa.binder);
 eq("source-audit-original-binder-agreement",cs.binder,ca.binder);
 eq("independent-current-argument-extraction",U.args(S,endpoint),args);
 eq("independent-parent-argument-extraction",U.args(PS,parentEndpoint),args);
 eq("metadata-exact-24-arguments",M.endpoints[0].argument_names,args);
 eq("metadata-argument-count",M.endpoints[0].argument_count,24);
 eq("whole-source-parent-conclusion-inverse",cs.return_type,"("+ps.return_type+") ∧\n    "+extra);
 eq("whole-expanded-audit-parent-inverse",ca.return_type,"("+pa.return_type+") ∧\n    "+extra);
 eq("metadata-complete-current-header",M.endpoints[0].complete_public_header,cs.header+" ");
 const auditBody=A.slice(auditStart,A.indexOf("\n#print",auditStart));
 eq("metadata-complete-literal-audit-body",M.endpoints[0].definition_expanded_imported_example,auditBody);
 check("audit-full24-exact-application",A.includes("  "+module+"."+endpoint+" "+args.join(" ")+"\n"),"All original input positions are preserved.");
 eq("audit-one-example",(A.match(/^example/gm)||[]).length,1);
 eq("audit-full-endpoint-query",Array.from(A.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),[module+"."+endpoint]);
 eq("source-full-endpoint-query",Array.from(S.matchAll(/^#print axioms (.+)$/gm),x=>x[1]),[endpoint]);
 eq("parent-retained-type-is-actual-acceptance-extract",PA,R.full_types[0]);
 eq("parent-source-binding-source",B.source,U.pin(PS));
 eq("parent-source-binding-full-header",B.complete_source_header,ps.header+" ");
 eq("parent-source-binding-full-audit",B.complete_retained_audit,PA);
 eq("parent-source-and-audit-true24-counts",[B.argument_count,B.accepted_audit_argument_count],[24,24]);
 eq("parent-accepted-source-SHA",R.source_sha256,U.pin(PS).sha256);
 eq("parent-exact-carrier",[R.carrier,B.source_owner,I.authorities[0].carrier],["98c6166493cf90d3bf9b4cc801612fe01043f5fd","98c6166493cf90d3bf9b4cc801612fe01043f5fd","98c6166493cf90d3bf9b4cc801612fe01043f5fd"]);
 check("stale-full16-label-explicitly-preserved",R.status.includes("FULL16")&&B.qualification.includes("24 explicit arguments")&&B.legacy_status_label===R.status,"Historical acceptance label is not silently relabeled as a different theorem.");
 eq("raw-parent-audit-file-not-confused-with-retained-type",R.audit_sha256===U.pin(PA).sha256,false);
 eq("source-authorities-preserve-parent-versus-pending",I.authorities.map(x=>x.status),["ACCEPTED_EXISTING_SOURCE_OBJECT_UNCHANGED","SOURCE_ONLY_UNCOMPILED","SOURCE_ONLY_UNCOMPILED"]);
 eq("current-no-added-premise",[M.new_public_hypotheses,I.scope.new_public_hypotheses],[0,0]);
 eq("exact-conclusion-side-guard",M.guarded_conclusion,extra);
 check("guard-not-a-public-input",!cs.binder.includes("columnSum b B 4 = 13")&&!cs.binder.includes("[4,14,2,16,6]"),"Both new assumptions occur only in the added implication proof.");
 check("time19-is-internal",!cs.binder.includes("19 ≤ t")&&S.includes("have ht19 : 19 ≤ t := by omega"),"The original24 interface is unchanged.");
 check("public-current-r-range-preserved",cs.binder.includes("(hr0 : 5 ≤ r) (hr1 : r ≤ 8)"),"The theorem still covers5,6,7,8.");
 for(const label of ["source","audit"]){const x=label==="source"?S:A;check(label+"-namespace-opens",x.includes("open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory")&&x.includes("open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate"),"All original lexical scopes are retained.");check(label+"-no-free-proof-hole",!/\b(sorry|admit|native_decide|unsafe|partial|axiom)\b/.test(x),"No admission/native computation bypass.");}
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check("source-strict-option:"+opt,S.includes("set_option "+opt),opt);
 check("no-unqualified-backCarry-use",!/\bbackCarry\b/.test(S+A),"The generic backward theorem hides its own DecimalZeroGap names; no missing lexical open is introduced here.");
 function strip(s){s=s.trim();while(s.startsWith("(")){let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")"){d--;if(d===0){last=i;break;}}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,op){s=strip(s);let d=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(d===0&&s.startsWith(op,i))return[s.slice(0,i).trim(),s.slice(i+op.length).trim()];}return null;}
 function project(s,path){for(const n of path){const p=split(s,"∧");if(!p)throw Error("bad conjunction projection "+path);s=p[n-1];}return strip(s);}
 function existsBody(s){s=strip(s);if(!s.startsWith("∃"))throw Error("not existential");let d=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{".includes(c))d++;else if(")]}".includes(c))d--;else if(c===","&&d===0)return s.slice(i+1).trim();}throw Error("existential comma");}
 function flatAnd(s){const p=split(s,"∧");return p?[strip(p[0]),...flatAnd(p[1])]:[strip(s)];}
 eq("parent-projection-2-1",norm(project(ps.return_type,[2,1])),"13 ≤ L");
 const holder=project(ps.return_type,[1,1,2,1]),holderFields=flatAnd(holder);
 eq("parent-holder-projection10",holderFields.length,10);
 eq("parent-holder-widths-and-cuts",holderFields.slice(0,6).map(norm),["6 ≤ C","6 ≤ B","U = B","B = C","carry (columnSum c C) C = 0","carry (columnSum b B) B = 0"]);
 const parentExists=project(ps.return_type,[2,2]),jBody=existsBody(parentExists),jParts=split(jBody,"∧");
 eq("same-j-canonical-witness",norm(jParts[0]),"Canonical (orbit 196 (t-6)) j J");
 const branches=split(jParts[1],"∨");
 check("exact-two-ancestry-arms",!!branches,"The proof splits the original witness disjunction.");
 eq("growing-arm-prefix-projection",norm(project(branches[0],[2,2,1])),"wordPrefix (columnSum c C) 5 = [4,11,15,10,11]");
 const olderFields=flatAnd(existsBody(branches[1]));
 eq("older-arm-exact18-conjuncts",olderFields.length,18);
 eq("older-arm-canonical-time-width-fields",olderFields.slice(0,11).map(norm),["Canonical (orbit 196 (t-7)) g G","Canonical (orbit 196 (t-8)) h H","columnSum f U 1 = 16","columnSum f U 2 = 13","6 ≤ J","6 ≤ G","9 ≤ H","J = C","G = J","G = H+1","L = H+4"]);
 eq("older-arm-clock-and-prefix-fields",olderFields.slice(12,17).map(norm),["wordPrefix (columnSum g G) 5 = [1,3,10,13,11]","wordPrefix (columnSum h H) 5 ∈ OldestFiveIncomingFork.forkSources","carry (columnSum h H) H = 1","carry (columnSum g G) G = 0","carry (columnSum j J) J = 0"]);
 const coupled=split(olderFields[11],"∨");
 eq("coupled-six-exact",flatAnd(coupled[0]).map(norm),["wordPrefix (columnSum c C) 5 = [4,14,2,16,6]","wordPrefix (columnSum j J) 5 = [2,7,1,8,3]"]);
 eq("coupled-eight-exact",flatAnd(coupled[1]).map(norm),["wordPrefix (columnSum c C) 5 = [4,14,2,16,8]","wordPrefix (columnSum j J) 5 = [2,7,1,8,4]"]);
 const proofSpans={
  parent_call:"ActualElevenOlderIncomingForks.actual196_older_incoming_forks\n      "+args.join(" "),
  retain_whole_parent:"refine ⟨hParent, ?_⟩\n  intro hB4 hBad",
  numeric_time:"DecimalWidthGrowth.numeric196_width_bounds t",
  current_width:"(DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d z L N hd hz).1",
  holder:"_hf18, _hb9, _hc4, _hTriple⟩ := hParent.1.1.2.1",
  same_witness:"obtain ⟨j, J, hj, hBranch⟩ := hParent.2.2",
  other_growing_exclusion:"hGrowing.2.2.1.symm.trans hBad",
  other_prefix_exclusion:"hBad.symm.trans hEight.1",
  derive_low_prefix:"low_carries_from_prefixes (columnSum g G) (columnSum j J) hGP hJP",
  actual_m_four:"((List.all_eq_true.mp retained_fork_fourth)\n        (wordPrefix (columnSum h H) 5) hHP)",
  actual_m_four_conversion:"change columnSum h H 4 = 6 ∨ columnSum h H 4 = 15 at hM4",
  derive_j_width:"have hJH : J = H+1 := by omega",
  k_admissibility:"have hKAdmissible : Admissible (H+1) (columnSum g G) := by\n      simpa only [← hGH] using",
  j_admissibility:"have hJAdmissible : Admissible (H+1) (columnSum j J) := by\n      simpa only [← hJH] using",
  k_terminal:"have hKTerminal : carry (columnSum g G) (H+1) = 0 := by\n      simpa only [← hGH] using hgNG",
  j_terminal:"have hJTerminal : carry (columnSum j J) (H+1) = 0 := by\n      simpa only [← hJH] using hjNG",
  growing_edge_room:"have hMK : ∀ i, i < H+1 →\n        nextColumns (columnSum h H) H i = columnSum g G i := by\n      intro i hi\n      exact hHG i (by omega)",
  nongrowing_edge_width:"have hAt := hGJedge i (by omega)\n      simpa only [← hGH] using hAt",
  same_fourth_output:"have hAt := (hJCedge 4 (by omega)).trans hC4\n      simpa only [← hJH] using hAt",
  actual_fifth_transport:"exact (hJCedge 5 (by omega)).symm.trans hAt",
  same_fifth_contradiction:"have hImpossible : (18 : Nat) ≤ 9 := by\n      simpa only [hEighteen] using hForward.1",
  exact_false_numeral:"exact (by decide : ¬ ((18 : Nat) ≤ 9)) hImpossible"
 };
 for(const [key,v] of Object.entries(proofSpans))check("exact-proof-composition:"+key,S.includes(v),v);
 const edges=[{name:"CB",old:5,next:4,u:"c",v:"b",U:"C",V:"B",hu:"hc",hv:"hbStep"},{name:"HG",old:8,next:7,u:"h",v:"g",U:"H",V:"G",hu:"hh",hv:"hgStep"},{name:"GJ",old:7,next:6,u:"g",v:"j",U:"G",V:"J",hu:"hg",hv:"hjStep"},{name:"JC",old:6,next:5,u:"j",v:"c",U:"J",V:"C",hu:"hj",hv:"hcStep"}];
 for(const e of edges){check("time-normalization:"+e.name,S.includes("rw [show t-"+e.old+"+1 = t-"+e.next+" by omega]"),"Derived from actual t>=19.");check("actual-canonical-edge:"+e.name,S.includes("canonical_next_columns (orbit 196 (t-"+e.old+")) "+[e.u,e.v,e.U,e.V,e.hu,e.hv].join(" ")),e);}
 const edgeFixtures=[];for(const t of [19,20,21,100,1000000])for(const e of edges)edgeFixtures.push({t,edge:e.name,left:Math.max(0,t-e.old)+1,right:Math.max(0,t-e.next)});
 check("Nat-successor-subtraction-fixtures",edgeFixtures.every(e=>e.left===e.right),edgeFixtures);
 eq("time19-numeric-bound",2*13-7,19);
 check("representation-next-contract",F.includes("theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)\n    (hcan : Canonical n d L)\n    (hrep : ∀ i, i < L → columnSum d L i = q i) :\n    ∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧\n      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i"),"Exact Foundation source contract.");
 check("numeric-width-contract",F.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"),"The current canonical width supplies internal time room.");
 check("canonical-admissibility-contract",F.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L)"),"All actual rows are admissible without new premises.");
 const helperPattern="(hrep i (by omega)).symm.trans (hcols i (by omega))";
 check("canonical-edge-correct-equality-direction",S.includes("exact "+helperPattern),"Reverse representation output equality, then compose canonical-column agreement.");
 check("accepted-edge-pattern-availability",raw("context/GrowthBranches.lean.txt").includes(helperPattern)&&raw("context/OldestFork.lean.txt").includes(helperPattern),"Same actual existing imported API pattern is present in both retained accepted source suppliers.");
 check("fork-import-is-transitive",raw("context/GrowthBranches.lean.txt").startsWith("import P196.Direct196Nongrowth.OldestFiveIncomingFork\n"),"The parent imports GrowthBranches and thereby the existing fork namespace.");
 function literal(source,name){const at=source.indexOf("def "+name+" "),a=source.indexOf(":=",at),start=source.indexOf("[",a);let d=0,end=-1;for(let i=start;i<source.length;i++){if(source[i]==="[")d++;if(source[i]==="]"){d--;if(d===0){end=i+1;break;}}}if(start<0||end<0)throw Error("list "+name);const s=source.slice(start,end);if(!/^[\[\](),0-9\s]+$/.test(s))throw Error("nonliteral list "+name);return{raw:s,rows:JSON.parse(s.replace(/\(/g,"[").replace(/\)/g,"]"))};}
 const forks=literal(raw("context/OldestFork.lean.txt"),"forkSources"),triples=literal(raw("context/TwoRank.lean.txt"),"retainedTriples"),quadruples=literal(raw("context/TwoRank.lean.txt"),"retainedQuadruples");
 eq("existing-fork-count",forks.rows.length,16);
 check("all-existing-fork-fifth-coefficients",forks.rows.every(r=>r.length===5&&(r[4]===6||r[4]===15)),forks.rows.map(r=>r[4]));
 check("retained-literal-fork-audit",A.includes(forks.raw),"All16 original rows remain in the literal audit.");
 eq("complete-existing-tables",[triples.rows.length,quadruples.rows.length],[9,11]);
 check("retained-literal-nine-and-eleven-tables",A.includes(triples.raw)&&A.includes(quadruples.raw),"Exact complete original two-rank tables remain before the new guard.");
 const excluded=triples.rows.filter(r=>r[1][4]===13&&JSON.stringify(r[2])==="[4,14,2,16,6]");
 const retained=quadruples.rows.filter(r=>r[2][4]===14&&JSON.stringify(r[3])==="[4,14,2,16,6]");
 eq("exactly-two-guarded-triples",excluded,[[[18,16,13,5,7],[9,8,6,12,13],[4,14,2,16,6]],[[18,16,13,5,8],[9,8,6,12,13],[4,14,2,16,6]]]);
 eq("retained-r7-r8-output14",retained.map(r=>({r:r[0][4]-7,G4:r[2][4],Hprefix:r[3]})),[{r:7,G4:14,Hprefix:[4,14,2,16,6]},{r:8,G4:14,Hprefix:[4,14,2,16,6]}]);
 const carries=q=>{const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;},kCarries=carries([1,3,10,13,11]),jCarries=carries([2,7,1,8,3]);
 eq("actual-K-prefix-carry-recursion",kCarries,[0,0,0,1,1,1]);
 eq("actual-J-prefix-carry-recursion",jCarries,[0,0,0,0,0,0]);
 for(const [prefix,label,word] of [["hk","k",[1,3,10,13,11]],["hj","j",[2,7,1,8,3]]])for(let i=0;i<5;i++)check("exact-actual-prefix-coefficient:"+prefix+i,S.includes("change "+label+" "+i+" = "+word[i]+" at "+prefix+i),"Definitional extraction of the SAME actual row.");
 function tokens(s){const a=[];let d=0,v="";for(const c of s){if("([{".includes(c))d++;else if(")]}".includes(c))d--;if(/\s/.test(c)&&d===0){if(v){a.push(v);v="";}}else v+=c;}if(v)a.push(v);return a;}
 const backwardName="OlderBranchSixthEighteen.two_nongrowing_after_growth_sixth_eighteen",forwardName="NongrowingSixThirteenPrefix.nongrowing_six_to_thirteen_forces_next_upper_nine";
 const bStart=S.indexOf(backwardName,S.indexOf("have hBackward")),bEnd=S.indexOf("\n    have hEighteen",bStart),fStart=S.indexOf(forwardName,S.indexOf("have hForward")),fEnd=S.indexOf("\n  obtain ⟨j,",fStart);
 const bArgs=tokens(S.slice(bStart,bEnd)).slice(1),fArgs=tokens(S.slice(fStart,fEnd)).slice(1);
 eq("literal-backward19-application",bArgs,["(columnSum h H)","(columnSum g G)","(columnSum j J)","H","(NormalizationBridge.canonical_admissible (orbit 196 (t-8)) h H hh)","hKAdmissible","hJAdmissible","(by omega)","hhG","hKTerminal","hJTerminal","hMK","hKJ","hM4","hK4","hJ4","hKcarry4","hJcarry4","hCurrent4"]);
 eq("literal-forward8-application",fArgs,["(columnSum c C)","C","(NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)","hC6","hcNG","hC3","hC4","hNext4"]);
 const BS=raw("context/Backward.lean.txt"),FS=raw("context/Forward.lean.txt"),BR=JSON.parse(raw("context/BackwardIndependentReview.json")),FR=JSON.parse(input.forward_review_raw);
 eq("backward-source-approved",U.pin(BS),BR.pins.source);
 eq("forward-source-approved",U.pin(FS),FR.source);
 eq("backward-independent-review-identity",U.pin(raw("context/BackwardIndependentReview.json")),{bytes:22726,sha256:"d56e5d1b1cc40a7bfa229e577803d88768c8c0dce4fb7f8599a79bc545deed64",git_blob:"394c4488d20e6f7d67f3a24d6346c52802bc479d"});
 eq("forward-independent-review-identity",U.pin(input.forward_review_raw),{bytes:113864,sha256:"9c48c5e162a4668505aa62cc3f8cce1b0b4ab3101987bc44fee8ca59ce363503",git_blob:"7227d5e7b14077319dff4dfc6343e892f3929858"});
 eq("genuine-prior-source-review-results",[BR.failed,FR.failed,BR.independent_checks,FR.independent_checks],[0,0,117,111]);
 const bParams=U.args(BS,"two_nongrowing_after_growth_sixth_eighteen"),fParams=U.args(FS,"nongrowing_six_to_thirteen_forces_next_upper_nine");
 eq("supplier-explicit-arity",[bParams.length,fParams.length,bArgs.length,fArgs.length],[19,8,19,8]);
 const mappings={backward:bParams.map((p,i)=>({parameter:p,actual:bArgs[i]})),forward:fParams.map((p,i)=>({parameter:p,actual:fArgs[i]}))};
 const built=new Function(raw("build_source.js"))()(I),author=new Function(raw("check_source.js"))()(I,built);
 for(const [path,actual] of [[P.source_file,built.source],[P.audit_file,built.audit],[P.metadata_file,built.metadata_raw],["AUTHOR_DATA_REPORT.json",JSON.stringify(author,null,2)+"\n"]])eq("whole-author-reproduction:"+path,actual,raw(path));
 eq("author-check-counts",[author.checks_count,author.findings_count,author.failed],[85,14,0]);
 const history=JSON.parse(raw("HARNESS_HISTORY.json"));
 check("author-only-harness-correction-retained",history.entries.length===1&&history.source_changed===false&&history.audit_changed===false&&history.entries[0].cause.includes("orbit196"),"Only an overbroad textual19 assertion was repaired; all old checker bytes remain in the packet.");
 const oldCheck=raw("history/check_source_initial.js"),newCheck=raw("check_source.js");
 check("harness-delta-small",Math.abs(U.pin(oldCheck).bytes-U.pin(newCheck).bytes)===6,"The exact preserved checker-only assertion delta is six bytes.");
 eq("zero-native-host-provider-ref",[P.native,P.host,P.provider_originals,P.refs],[0,0,0,0]);
 check("finite18-not-imported",!/^import .*18|^import .*Obstruction/gm.test(S),"The finite history exploration is a separate draft and supplies no proof premise.");
 const findings=[
 {name:"Whole original24 domain",status:"PASS",detail:"All public binder bytes and all24 argument positions equal the accepted OlderForks source and retained full audit. No G4, prefix, canonical edge, time19, room or free carry assumption was added."},
 {name:"Entire parent result retained",status:"PASS",detail:"The whole original source conclusion and whole literal imported audit conclusion are recovered by deleting only the added outer conjunction. The proof returns the exact existing hParent."},
 {name:"Precise guarded exclusion",status:"PASS",detail:"Only actual columnSum b B4=13 implies the C-row prefix cannot be[4,14,2,16,6]. The two retained triples with output13 are affected; the actual r7/r8 output14 quadruples remain."},
 {name:"Same historical witnesses",status:"PASS",detail:"The proof obtains j,g,h from the preserved OlderForks existential, not a newly chosen ancestry. Original supplied c and b remain the final H/G rows."},
 {name:"Conjunction projection audit",status:"PASS",detail:"An independent parent-expression parser checks hParent.2.1, hParent.1.1.2.1, hParent.2.2, the growing prefix projection, all18 older-arm fields and both coupled prefix arms."},
 {name:"Internal temporal room",status:"PASS",detail:"The original13<=L and exact canonical numeric bound2L<=t+7 imply19<=t. All four t-offset successor equalities are explicitly normalized before canonical transport."},
 {name:"Four actual canonical edges",status:"PASS",detail:"representation_next is composed in the correct direction with existing canonical_columns_agree, matching accepted GrowthBranches/OldestFork source patterns. No generic clock is substituted for a different edge."},
 {name:"Growing-then-nongrowing widths",status:"PASS",detail:"The older branch supplies G=J=C=H+1 and H>=9. The backward theorem is instantiated with N=H; admissibility, terminal carries and each edge width use explicit equality rewrites."},
 {name:"Exact earlier prefix cuts",status:"PASS",detail:"The actual K-prefix[1,3,10,13,11] gives lowcarry4=1 and K4=11; the actual J-prefix[2,7,1,8,3] gives lowcarry4=0 and J4=3 by literal recursive carry evaluation."},
 {name:"Existing16 fork rows only",status:"PASS",detail:"Every retained M-prefix has fourth indexed coefficient6 or15. The source uses the original finite list membership; it performs no new arbitrary predecessor census."},
 {name:"Backward19 application",status:"PASS",detail:"All19 actual arguments are explicitly mapped to the independently reviewed aad299 theorem. Its output is transported through the SAME J-to-C edge to columnSum c C5=18."},
 {name:"Forward8 application",status:"PASS",detail:"All8 arguments use the SAME actual C-row, its nongrowth, prefix entries16/6 and the actual C-to-B output13. The reviewed cef1a9 theorem yields that same C5<=9."},
 {name:"Branch and final contradictions",status:"PASS",detail:"The other growing arm and coupled-eight arm are excluded by exact list coefficients11!=14 and6!=8. The remaining contradiction is the explicit numeral inequality18<=9."},
 {name:"Full literal imported audit",status:"PASS",detail:"The existing accepted full type, its original lists and every branch remain literally present. The new full24 example calls the exact endpoint and adds only the guarded conclusion."},
 {name:"Historical acceptance arity",status:"QUALIFIED",detail:"The older acceptance status string saysFULL16 historically, but its actual complete source and retained audit have24 arguments. The raw original audit-file SHA differs from the extracted literal-type text; those identities remain distinct."},
 {name:"Source authority and dependency status",status:"SOURCE_ONLY",detail:"The parent is reused from its existing accepted record. Both new generic producers and this consumer are source-only at this freeze; their source reviews do not supply native objects or admission credit."},
 {name:"Exact author construction",status:"PASS_DATA",detail:"The current source, expanded audit, metadata and complete85+14 author report reproduce byte-for-byte. The one author-only checker assertion correction is preserved separately."},
 {name:"Static syntax qualification",status:"PASS_SOURCE_ONLY",detail:"Namespace scope, imported API patterns, Nat subtraction rooms, equality directions, width normalization and full applications were inspected. No Lean elaboration, kernel or performance result is asserted."},
 {name:"Reviewer serialization correction",status:"DISCLOSED_HARNESS_ONLY",detail:"Two initial reviewer assertions omitted the single trailing space retained in current and parent metadata headers. Each assertion was corrected to compare the exact documented serialization. Both failed reviewer programs and their exact two-statement delta are preserved separately; source, audit, packet and proof bytes never changed."},
 {name:"Execution boundary",status:"SOURCE_ONLY",detail:"Independent review uses deterministic cloud JavaScript over complete immutable inputs only. No host/Python/native execution, provider-original acquisition or ref change occurred."}
 ];
 return {schema:"p196-actual-older-six-thirteen-exclusion-independent-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NATIVE_PENDING",reviewer:"verification_route",source_packet:U.pin(input.packet_raw),source:U.pin(S),audit:U.pin(A),parent_source:U.pin(PS),parent_retained_audit:U.pin(PA),source_authorities:{backward_review:U.pin(raw("context/BackwardIndependentReview.json")),forward_review:U.pin(input.forward_review_raw)},independent_checks:checks.length,passed:checks.length,failed:0,checks,findings_count:findings.length,findings,full_endpoint_table:[{module,endpoint,fully_qualified_name:module+"."+endpoint,explicit_argument_count:24,explicit_arguments:args,complete_public_header:cs.header,complete_literal_audit:auditBody}],parent_projection_checks:{holderFields,olderFields,original_binders:cs.binder},actual_supplier_application:mappings,retained_scope:{triples:triples.rows,quadruples:quadruples.rows,guarded_triples:excluded,preserved_G4_14:retained},actual_carry_checks:{k_prefix:[1,3,10,13,11],kCarries,j_prefix:[2,7,1,8,3],jCarries},scope:{full_endpoints:1,explicit_arguments:24,new_public_hypotheses:0,native:0,host:0,provider_originals:0,refs:0,source_only_generic_dependencies:2}};
}
