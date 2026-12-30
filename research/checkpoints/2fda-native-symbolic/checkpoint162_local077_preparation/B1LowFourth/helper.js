{
  "schema": "p196.c2-bone-nongrowing-low-fourth.metadata-helper.v1",
  "status": "SOURCE_ONLY_NATIVE_PENDING",
  "functions": {
    "identity": "function identity(raw) {\n  const bytes = s => {const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;};\n  const hex=x=>(x>>>0).toString(16).padStart(8,\"0\");\n  const pad=a=>{const b=a.slice(),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;};\n  const rol=(a,n)=>(a<<n)|(a>>>(32-n)),ror=(a,n)=>(a>>>n)|(a<<(32-n));\n  function sha1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}const v=[A,B,C,D,E];for(let i=0;i<5;i++)h[i]=(h[i]+v[i])|0;}return h.map(hex).join(\"\");}\n  function sha256(a){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64);for(let o=0;o<b.length;o+=64){for(let i=0;i<16;i++)w[i]=(b[o+4*i]<<24)|(b[o+4*i+1]<<16)|(b[o+4*i+2]<<8)|b[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const s1=ror(E,6)^ror(E,11)^ror(E,25),ch=(E&F)^(~E&G),t1=(H+s1+ch+k[i]+w[i])|0,s0=ror(A,2)^ror(A,13)^ror(A,22),maj=(A&B)^(A&C)^(B&C),t2=(s0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return h.map(hex).join(\"\");}\n  const b=bytes(raw);return{blob:sha1(bytes(\"blob \"+b.length+\"\\0\").concat(b)),sha256:sha256(b),bytes:b.length};\n}",
    "declarations": "function declarations(raw,H){\n const re=/^(private )?(theorem|lemma|def|structure|abbrev|inductive)\\s+([A-Za-z0-9_'.]+)/gm,all=[...raw.matchAll(re)];\n return all.map((m,i)=>{let end=i+1<all.length?all[i+1].index:raw.length;const cut=raw.slice(m.index,end).search(/^#print axioms |^end(?:\\s|$)/m);if(cut>=0)end=m.index+cut;const text=raw.slice(m.index,end).trimEnd();let h=text;const b=text.indexOf(\":=\"),w=text.search(/\\bwhere\\b/);if([\"structure\",\"inductive\"].includes(m[2])&&w>=0)h=text.slice(0,w+5);else if(b>=0)h=text.slice(0,b).trimEnd();return{name:m[3],kind:m[2],visibility:m[1]?\"private\":\"public\",start:m.index,end:m.index+text.length,line:raw.slice(0,m.index).split(\"\\n\").length,header:h,header_pin:H(h),complete_text:text,complete_pin:H(text)};});\n}",
    "build": "function buildBOneLowFourth(inputs,H,E) {\n const {base,base_pin,base_index,base_intake,sources,previous_sources,dedup,research_note,transforms,copy_donor,interruption}=inputs;\n const checks=[], check=(id,ok,evidence)=>checks.push({id,status:ok?\"PASS\":\"FAIL\",evidence});\n const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const pinSame=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;\n const docs=JSON.parse(JSON.stringify(base.defining_documents)), new_interfaces=[];\n function addDoc(module,source,raw,names){\n  let d=docs.find(x=>x.module===module);\n  if(!d){d={module,source,complete_source:raw,requested_interfaces:[],selected_interfaces:[]};docs.push(d);}\n  const ds=E(raw,H);\n  for(const name of names){\n   if(d.selected_interfaces.some(x=>x.name===name))continue;\n   const dec=ds.find(x=>x.name===name);if(!dec)throw Error(\"Exact defining declaration absent: \"+module+\".\"+name);\n   const span={module,source,requested_name:name,occurrence:0,...dec};\n   d.requested_interfaces.push({name});d.selected_interfaces.push(span);new_interfaces.push(span);\n  }\n }\n const actual=docs.find(d=>d.module===\"P196.Agent104P620Witness.ActualPrefix\");\n addDoc(actual.module,actual.source,actual.complete_source,[\"actual_overflowTail\"]);\n const copyNames=[\"prefix_four_frame\",\"reverse_frame\",\"nongrowing_emission\",\"two_eleven_first_scalar\",\"ten_four_sixteen_forward_nongrowing\"];\n addDoc(copy_donor.module,copy_donor.pin,copy_donor.raw,copyNames);\n addDoc(previous_sources[0].module,previous_sources[0].pin,previous_sources[0].raw,[\"BOneNongrowingUpperSecondPort\",\"BOneNongrowingSecondPortEarlierHistory\",\"BOneSecondPortHistory\"]);\n addDoc(previous_sources[1].module,previous_sources[1].pin,previous_sources[1].raw,[\"C2TerminalBOneSecondPortSource\",\"OriginalC2BOneSecondPortHistory\",\"IncomingSeventeenC2BOneSecondPort\",\"first_hit_k1_c2_bone_second_port\"]);\n const pending=JSON.parse(JSON.stringify(base.pending_source_dependencies));\n for(const s of previous_sources)pending.push({module:s.module,source:s.pin,imports:[...s.raw.matchAll(/^import\\s+(\\S+)$/gm)].map(m=>m[1]),status:\"SOURCE_ONLY_NATIVE_PENDING\",native_status:\"NEVER_STARTED\",native_invocations:0,complete_packet:base_pin,packet_index:base_index,qualification:\"The exact second-port pair is a pending prerequisite. Independent peer/native authority is not inferred.\"});\n const sourceRecords=sources.map((s,i)=>{\n  const namespace=s.raw.match(/^namespace\\s+(\\S+)/m)?.[1],declarations=E(s.raw,H),imports=[...s.raw.matchAll(/^import\\s+(\\S+)$/gm)].map(m=>m[1]);\n  const endpoints=declarations.filter(d=>d.kind===\"theorem\"&&d.visibility===\"public\").map(d=>namespace+\".\"+d.name);\n  const prints=[...s.raw.matchAll(/^#print axioms ([^\\s]+)\\s*$/gm)].map(m=>m[1].includes(\".\")?m[1]:namespace+\".\"+m[1]);\n  check(\"source.identity.\"+s.module,pinSame(H(s.raw),s.pin),s.pin);\n  check(\"source.publication.\"+s.module,s.publication?.created&&s.publication?.full_readback,s.publication);\n  check(\"source.audit-order.\"+s.module,same(prints,endpoints),prints);\n  check(\"source.hygiene.\"+s.module,!/\\b(?:sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/gm.test(s.raw),{native:0});\n  for(const d of declarations){\n   check(\"declaration.span.\"+s.module+\".\"+d.name,s.raw.slice(d.start,d.end)===d.complete_text,{start:d.start,end:d.end,pin:d.complete_pin});\n   check(\"declaration.header.\"+s.module+\".\"+d.name,d.complete_text.startsWith(d.header)&&pinSame(H(d.header),d.header_pin),d.header_pin);\n  }\n  return {key:i===0?\"cap-c2-bone-nongrowing-low-fourth\":\"cap-original-c2-bone-low-fourth\",module:s.module,namespace,source:s.pin,complete_source:s.raw,imports,endpoints,declarations,native_status:\"NEVER_STARTED\",current_source_invocations:0,prior_source_invocation_count:0,expected_object:null,publication_status:\"PUBLISHED_EXACT_FULL_READBACK\"};\n });\n for(const d of docs)check(\"defining-document.identity.\"+d.module,pinSame(H(d.complete_source),d.source),d.source);\n for(const d of new_interfaces){\n  const doc=docs.find(x=>x.module===d.module);\n  check(\"new-interface.span.\"+d.module+\".\"+d.name,doc.complete_source.slice(d.start,d.end)===d.complete_text,{source:d.source,span:d.complete_pin});\n  check(\"new-interface.header.\"+d.module+\".\"+d.name,d.complete_text.startsWith(d.header)&&pinSame(H(d.header),d.header_pin),d.header_pin);\n }\n const donor=E(copy_donor.raw,H);\n const copies=copyNames.map(name=>{\n  const od=donor.find(d=>d.name===name),nd=sourceRecords[0].declarations.find(d=>d.name===name);\n  check(\"attributed-copy.\"+name,od.complete_text===nd.complete_text,{source:copy_donor.pin,old:od.complete_pin,current:nd.complete_pin});\n  return {name,donor_module:copy_donor.module,donor_source:copy_donor.pin,donor_complete_text:od.complete_text,current_complete_text:nd.complete_text,donor_pin:od.complete_pin,current_pin:nd.complete_pin,mathematical_credit:0,qualification:\"Exact private support copy from the preceding pending NG source; old attribution is retained and no new mathematics is credited to this support.\"};\n });\n const allRows=new Map([...base.accepted_provider_closure,...pending,...sourceRecords].map(r=>[r.module,r]));\n for(const s of sourceRecords)for(const module of s.imports)check(\"direct-import.\"+s.module+\".\"+module,allRows.has(module),{module,source:allRows.get(module)?.source,status:allRows.get(module)?.status||\"ACCEPTED_OR_CURRENT\"});\n const t=transforms;\n const uf=t.upper.old.replace(\"def BOneNongrowingUpperSecondPort\",\"def BOneNongrowingUpperLowFourth\").replace(\"  BOneNongrowingUpperFirstPort t L j c n d ∧\",\"  BOneNongrowingUpperSecondPort t L j c n d ∧\")+\" ∧ (b=1 → c=0 ∧ s=0)\";\n check(\"record.upper.forward\",uf===t.upper.current,{old:H(t.upper.old),current:H(t.upper.current)});\n check(\"record.upper.reverse\",t.upper.current.slice(0,-\" ∧ (b=1 → c=0 ∧ s=0)\".length).replace(\"def BOneNongrowingUpperLowFourth\",\"def BOneNongrowingUpperSecondPort\").replace(\"  BOneNongrowingUpperSecondPort t L j c n d ∧\",\"  BOneNongrowingUpperFirstPort t L j c n d ∧\")===t.upper.old,{restored:H(t.upper.old)});\n const ef=t.earlier.old.replace(\"def BOneNongrowingSecondPortEarlierHistory\",\"def BOneNongrowingLowFourthEarlierHistory\").replace(\"  BOneNongrowingFirstPortEarlierHistory t L j c n d ∧\",\"  BOneNongrowingSecondPortEarlierHistory t L j c n d ∧\").replace(\"BOneNongrowingUpperSecondPort (t-2)\",\"BOneNongrowingUpperLowFourth (t-2)\");\n check(\"record.earlier.forward\",ef===t.earlier.current,{old:H(t.earlier.old),current:H(t.earlier.current)});\n check(\"record.earlier.reverse\",t.earlier.current.replace(\"def BOneNongrowingLowFourthEarlierHistory\",\"def BOneNongrowingSecondPortEarlierHistory\").replace(\"  BOneNongrowingSecondPortEarlierHistory t L j c n d ∧\",\"  BOneNongrowingFirstPortEarlierHistory t L j c n d ∧\").replace(\"BOneNongrowingUpperLowFourth (t-2)\",\"BOneNongrowingUpperSecondPort (t-2)\")===t.earlier.old,{restored:H(t.earlier.old)});\n const bf=t.both.old.replace(\"def BOneSecondPortHistory\",\"def BOneLowFourthHistory\").replace(\"  BOneFirstPortHistory t L j c n d ∧\",\"  BOneSecondPortHistory t L j c n d ∧\").replace(\"BOneNongrowingSecondPortEarlierHistory (t-1)\",\"BOneNongrowingLowFourthEarlierHistory (t-1)\");\n check(\"record.both.forward\",bf===t.both.current,{old:H(t.both.old),current:H(t.both.current)});\n check(\"record.both.reverse\",t.both.current.replace(\"def BOneLowFourthHistory\",\"def BOneSecondPortHistory\").replace(\"  BOneSecondPortHistory t L j c n d ∧\",\"  BOneFirstPortHistory t L j c n d ∧\").replace(\"BOneNongrowingLowFourthEarlierHistory (t-1)\",\"BOneNongrowingSecondPortEarlierHistory (t-1)\")===t.both.old,{restored:H(t.both.old)});\n const marker=\"     (c=1 ∧\";\n check(\"record.growing-arm-exact\",t.both.old.slice(t.both.old.indexOf(marker))===t.both.current.slice(t.both.current.indexOf(marker)),{marker});\n const suffix=\"\\n    ∧ (b=1 → BOneLowFourthHistory (t-1) K j c n digits)\";\n check(\"record.terminal.forward\",t.terminal.old.replace(\"def C2TerminalBOneSecondPortSource\",\"def C2TerminalBOneLowFourthSource\")+suffix===t.terminal.current,{old:H(t.terminal.old),current:H(t.terminal.current)});\n check(\"record.terminal.reverse\",t.terminal.current.slice(0,-suffix.length).replace(\"def C2TerminalBOneLowFourthSource\",\"def C2TerminalBOneSecondPortSource\")===t.terminal.old,{restored:H(t.terminal.old)});\n check(\"record.original.forward\",t.original.old.replace(\"def OriginalC2BOneSecondPortHistory\",\"def OriginalC2BOneLowFourthHistory\").replace(\"C2TerminalBOneSecondPortSource\",\"C2TerminalBOneLowFourthSource\")===t.original.current,{old:H(t.original.old),current:H(t.original.current)});\n check(\"record.original.reverse\",t.original.current.replace(\"def OriginalC2BOneLowFourthHistory\",\"def OriginalC2BOneSecondPortHistory\").replace(\"C2TerminalBOneLowFourthSource\",\"C2TerminalBOneSecondPortSource\")===t.original.old,{restored:H(t.original.old)});\n for(const [name,tr] of Object.entries(t))check(\"record.complete-source-containment.\"+name,sources.some(s=>s.raw.includes(tr.current))&&previous_sources.some(s=>s.raw.includes(tr.old)),{old:H(tr.old),current:H(tr.current)});\n const sole=sourceRecords[1].declarations.find(d=>d.name===\"first_hit_k1_c2_bone_low_fourth\").header;\n check(\"original.sole-first-hit-hypothesis\",sole.includes(\"(hseg : FirstHitSegment t W L g d) :\")&&!/\\(h(?:L|t|width|age)\\b/.test(sole),sole);\n const inventory={schema:\"p196.c2-bone-nongrowing-low-fourth.endpoint-inventory.v1\",status:\"SOURCE_ONLY_NATIVE_PENDING\",sources:sourceRecords.map(s=>({module:s.module,source:s.source,imports:s.imports,ordered_public_endpoints:s.endpoints,declarations:s.declarations.map(d=>({name:s.namespace+\".\"+d.name,kind:d.kind,visibility:d.visibility,header:d.header,header_pin:d.header_pin,complete_pin:d.complete_pin}))})),counts:{sources:2,declarations:sourceRecords.reduce((n,s)=>n+s.declarations.length,0),public_exports:sourceRecords.reduce((n,s)=>n+s.endpoints.length,0)}};\n const operations={native:0,kernel_decisions:0,proof_replay:0,object_codecs:0,inverse_generation:0,scalar_census:0,host_actions:0,old_author_data_reproductions:0,old_peer_reproductions:0,new_metadata_validation:1,inherited_selected_interfaces_reused:base.selected_interface_count,new_selected_interfaces_bound:new_interfaces.length};\n const contract={schema:\"p196.c2-bone-nongrowing-low-fourth.complete-contract.v1\",status:\"SOURCE_ONLY_NATIVE_PENDING\",sources:sourceRecords,defining_documents:docs,selected_interface_count:docs.reduce((n,d)=>n+d.selected_interfaces.length,0),accepted_basis:base.accepted_basis,accepted_ledger:base.accepted_ledger,accepted_provider_closure:base.accepted_provider_closure,pending_source_dependencies:pending,external_imports:base.external_imports,endpoint_type_inventory:inventory,immediate_imports:sourceRecords.map(s=>({module:s.module,imports:s.imports.map(module=>({module,source:allRows.get(module)?.source,status:allRows.get(module)?.status||\"ACCEPTED_OR_CURRENT\"}))})),attributed_private_copies:copies,original_record_transforms:t,sole_original_header:sole,\n scope:[\n \"The preceding exact second-port record supplies the same terminal F=[10,4,7+9b,3+c+9r,4+c+n+c*j*n+9s] and b+r<=1, with every original witness, map and port retained.\",\n \"The new guarded actual theorem covers [10,4,16,3+c,4+c+n+c*j*n+9s] at width>=6. It concludes c=0 and s=0; it makes no bare [10,4,16] or whole original b1 exclusion.\",\n \"Head10's possible growing source9 is treated with lower carry0. Third16 then excludes that mode. The other two competing growing modes are excluded by the complete original prefix frames.\",\n \"The exact three nongrowing prefixes are [5,2,8,1+c], [2,11,3,10+c] and [1,5,11,14+c]. Every link carries its same canonical predecessor and full map; its width remains L.\",\n \"The three lower-four carries are0,1,1 and every source reverse-four bit plus c equals1. The fifth expressions therefore remain tied to the original independent j,c,n,s.\",\n \"For c=1 the coupled fifth bounds are <=8,<=3,<=1. The final genuine growing predecessor has delayed fifth contribution>=7, so this case is impossible.\",\n \"For c=0,s=1 the coupled fifth bounds are >=16,>=17,>=18. The final genuine growing predecessor has delayed fifth<=8 and other digit<=9, so its fifth is<=17 and this case is impossible.\",\n \"The terminal second-bit-one arm already has r=0 by b+r<=1. Applying the generic result appends only (b=1 -> c=0 and s=0) to that same selected source. All b=0 terminal choices remain.\",\n \"The complete preceding upper-source, NG earlier and combined incoming records are retained as leading conjuncts. The separate original growing R/E/B/C arm is byte-exact.\",\n \"The original terminal record literally appends the new consequence. All old b0 fields, fifth/sixth restrictions, original time/width guards and same g,d,p witnesses remain; the final theorem has FirstHitSegment as its sole premise.\",\n \"Five private support declarations are exact attributed copies. The competing two-eleven growing proof also reuses the earlier proof body with a changed irrelevant fourth tail. No native, scalar census, inverse generation, old author audit or peer reproduction is credited.\"\n],dedup,research_note,preparation_history:[interruption],inherited_authorities:{previous_packet:base_pin,previous_index:base_index,previous_intake:base_intake,previous_author_audit_repeated:false,previous_source_peer_repeated:false,previous_native_repeated:false},operations};\n const audit={schema:\"p196.c2-bone-nongrowing-low-fourth.author-metadata.v1\",status:checks.some(c=>c.status===\"FAIL\")?\"FAILED_METADATA\":\"PASS_METADATA_ONLY\",checks,counts:{checks:checks.length,pass:checks.filter(c=>c.status===\"PASS\").length,fail:checks.filter(c=>c.status===\"FAIL\").length,declarations:inventory.counts.declarations,exports:inventory.counts.public_exports,full_documents:docs.length,selected_interfaces:contract.selected_interface_count,inherited_interface_rows_reused:base.selected_interface_count,new_interface_rows:new_interfaces.length,exact_zero_credit_private_copies:copies.length},operations};\n const targets={schema:\"p196.c2-bone-nongrowing-low-fourth.targets.v1\",status:\"SOURCE_ONLY_NATIVE_PENDING\",targets:sourceRecords.map(s=>({key:s.key,module:s.module,namespace:s.namespace,source:s.source,imports:s.imports,endpoints:s.endpoints,ordered_public_endpoints:s.endpoints,ordered_audit_endpoints:s.endpoints,native_status:\"NEVER_STARTED\",current_source_invocations:0,prior_source_invocation_count:0,prior_native_calls:{strict_build:0,official_replay:0,imported_audit:0},expected_object:null,technical_target:false,historical_zero_credit_target:false,source_peer_status:\"UNASSIGNED_ROOT_TO_ALLOCATE\",current_direct_dependencies:contract.immediate_imports.find(x=>x.module===s.module).imports})),order:sourceRecords.map(s=>s.key),counts:inventory.counts,root_native_owner:\"/root\",source_changes_to_previous_modules:0};\n return {contract,audit,inventory,targets};\n}"
  },
  "input_manifest": {
    "base_contract": {
      "blob": "b7ff4ec0dca3f6b3f5629cbf9ec902f11cc165ec",
      "sha256": "19d028710f6ea644672901e9ddc8bb418b2ec9d024e8661b4971fe9fde97a90b",
      "bytes": 1380329
    },
    "base_index": {
      "blob": "6e12ced75ecc969a4d42ceaa7b7ff215ae39fd51",
      "sha256": "be675cfb1883010f50de1b2f4f892ac28906b16592e30e7f729517bcd324c849",
      "bytes": 2789
    },
    "base_intake": {
      "blob": "b0028ac39be41bc40c19e1e284c4b36c0fc21efb",
      "sha256": "47e0ce4f1d86b374bbbc5b5deb40097b43728ae10ea68b1b9a659906e9357aa3",
      "bytes": 11101
    },
    "current_sources": [
      {
        "module": "P196.Actual196C2BOneNongrowingLowFourth",
        "source": {
          "blob": "ae52f4e211280fb46678b953b7b1b33b69d0488e",
          "sha256": "e05c910b8cbd766327bcf86028917b8be4350c5ac2d29474b8192a0c348af010",
          "bytes": 29354
        }
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneLowFourth",
        "source": {
          "blob": "9e0f20032775a14670a95d1903e8cccdf1d96aa8",
          "sha256": "2bb026ed33f218b628b7f2d8f2b80526d492269254af39951ab7e81d3f04ffb9",
          "bytes": 8544
        }
      }
    ],
    "previous_sources": [
      {
        "module": "P196.Actual196C2BOneNongrowingSecondPort",
        "source": {
          "blob": "268190f166abe4f937fdaa63b623da9f3f27bbcc",
          "sha256": "b31f8f4915e3d452084f5ff312aac90c25eee0f0e6dfe258149795aca290c10f",
          "bytes": 27031
        }
      },
      {
        "module": "P196.Actual196OneGrowthFirstHitSeventeenOriginalC2BOneSecondPort",
        "source": {
          "blob": "2cdad0872c5f8d0bb43e14afbc5e3301da37b0f7",
          "sha256": "047c2977f754bf33e55502bbe9d177cdd951474e127e4e333fffe2d8c7795944",
          "bytes": 8333
        }
      }
    ],
    "copy_donor": {
      "module": "P196.Actual196C2BOneNongrowingSecondPort",
      "source": {
        "blob": "268190f166abe4f937fdaa63b623da9f3f27bbcc",
        "sha256": "b31f8f4915e3d452084f5ff312aac90c25eee0f0e6dfe258149795aca290c10f",
        "bytes": 27031
      }
    },
    "complete_current_contract": {
      "blob": "5fd0c01c971346969a5c8efa3e32188eb6590b14",
      "sha256": "b04c824697da0ebf909f80e41154e64463df575afb59a782c7499b2a2e709dbb",
      "bytes": 1460023
    }
  },
  "output_pins": {
    "contract": {
      "blob": "5fd0c01c971346969a5c8efa3e32188eb6590b14",
      "sha256": "b04c824697da0ebf909f80e41154e64463df575afb59a782c7499b2a2e709dbb",
      "bytes": 1460023
    },
    "audit": {
      "blob": "f51f4b616b95df37c55e7aceb7a0052bac841e53",
      "sha256": "965f59fff6ec35a65c1c64dc6b5aa378c86ce4e8aa3c0dd02fb2970851014264",
      "bytes": 66788
    },
    "inventory": {
      "blob": "9e6c5a67cf80b29e90cef3d4cedb8b833fbf2251",
      "sha256": "8fc3ba3427d16ffc6a40f2b751b0aca044b217de2f279c1cb558ecc39d2aab6a",
      "bytes": 32854
    },
    "targets": {
      "blob": "55756cc1ae4c4a7f858a9b0c791ff31588e767b7",
      "sha256": "570ba7b3682bda7a442ec3ac55c441e55cb5662682e44251182ec34e6b35cdcb",
      "bytes": 6078
    }
  },
  "observed_counts": {
    "checks": 167,
    "pass": 167,
    "fail": 0,
    "declarations": 36,
    "exports": 8,
    "full_documents": 38,
    "selected_interfaces": 168,
    "inherited_interface_rows_reused": 156,
    "new_interface_rows": 12,
    "exact_zero_credit_private_copies": 5
  },
  "qualification": "One new167-check metadata validation. Inherited156 selected interface rows, previous author/peer checks and all native proofs are reused without rerun. Exact previous contract and current full contract provide every UTF8 input; no host/native/provider/codec action.",
  "operations": {
    "native": 0,
    "kernel_decisions": 0,
    "proof_replay": 0,
    "object_codecs": 0,
    "inverse_generation": 0,
    "scalar_census": 0,
    "host_actions": 0,
    "old_author_data_reproductions": 0,
    "old_peer_reproductions": 0,
    "new_metadata_validation": 1,
    "inherited_selected_interfaces_reused": 156,
    "new_selected_interfaces_bound": 12
  }
}
