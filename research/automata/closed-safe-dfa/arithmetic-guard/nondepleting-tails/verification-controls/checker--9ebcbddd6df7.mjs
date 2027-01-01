/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

export const checkActualNondepletingTail = function(x,hash,canonical){
 const rows=[];const eq=(a,b)=>canonical(a)===canonical(b);const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const add=(name,ok,detail)=>rows.push({name,pass:!!ok,...(!ok?{detail}:{})});
 const audit=raw=>[...raw.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 add("source.identity",pinEq(hash(x.source),x.sourcePin));add("driver.identity",pinEq(hash(x.driver),x.driverPin));
 add("own.counts",x.declarations.length===9&&x.types.length===4&&x.declarations.filter(r=>r.visibility==="private").length===5);
 add("imports.exact",eq([...x.source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalActualStockCycle","P196.CarrySwitchOriginalNondepletingTail"]));
 add("driver.single_import",eq([...x.driver.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalActualNondepletingTail"]));
 add("source.driver.lexical_context",x.source.includes(x.lexical)&&x.driver.includes(x.lexical));
 for(const d of x.declarations){
  const p="declaration."+d.name+".";
  add(p+"full_slice",x.source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  add(p+"header_slice",x.source.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
  add(p+"full_hash",pinEq(hash(d.full_declaration),d.declaration_identity));
  add(p+"header_hash",pinEq(hash(d.full_header),d.header_identity));
  add(p+"current_owner",pinEq(d.source,x.sourcePin));
 }
 for(const t of x.types){
  const p="public_type."+t.name+".",d=x.declarations[t.api_declaration_locator[1]];
  add(p+"exact_declaration_locator",d.qualified_name===t.qualified_name&&d.visibility==="public");
  add(p+"exact_header_and_type",d.full_header===t.full_header&&d.full_type===t.full_type);
  add(p+"whole_imported_example",x.driver.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
  add(p+"example_identity",pinEq(hash(t.full_imported_example),t.example_identity));
  add(p+"full_explicit_application",t.full_imported_example.endsWith("@"+t.qualified_name+" "+t.explicit_arguments.join(" ")));
  add(p+"source_and_driver_owners",pinEq(t.source,x.sourcePin)&&pinEq(t.driver,x.driverPin));
  add(p+"no_greatest_or_low_bound",!/\bGreatestActual\b|\bhLow\b|\bLowBound\b/.test(t.full_header));
  add(p+"original_admissible_actual_profile_and_cycle",t.full_header.includes("(ha : FoldedDecimal.Admissible L q)")&&t.full_header.includes("(hc : ActualProfile q L threshold c)")&&t.full_header.includes("(hp : 0<p)")&&t.full_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
  if(t.name!=="actual_supplied_window_stock_phases")add(p+"all_coordinate_nonnegative_explicit",t.full_header.includes("(hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)"));
 }
 add("audit.source_order",eq(audit(x.source),x.types.map(t=>t.name)));
 add("audit.driver_order",eq(audit(x.driver),x.types.map(t=>t.qualified_name)));
 add("source.exact_declaration_names",eq([...x.source.matchAll(/^(?:private )?theorem (\S+)/gm)].map(m=>m[1]),x.declarations.map(d=>d.name)));
 add("source.no_added_axiom_or_execution_directive",!/^\s*(?:axiom|opaque|unsafe|#eval|#reduce)\b/m.test(x.source)&&!/\b(?:sorry|admit)\b/.test(x.source));
 for(const c of x.credits.private_adapters){
  const p="private_copy."+c.name+".",d=x.declarations.find(r=>r.name===c.name);
  add(p+"literal_complete_body",d.full_declaration===c.full_declaration);
  add(p+"donor_extent",x.tailSource.slice(c.donor_span[0],c.donor_span[1])===c.full_declaration);
  add(p+"current_extent",x.source.slice(c.current_span[0],c.current_span[1])===c.full_declaration);
  add(p+"identity",pinEq(hash(c.full_declaration),c.identity));
 }
 const rb=x.credits.return_rank_block;
 add("return_rank.literal_root_block",x.rootCycleSource.slice(rb.start_utf16,rb.end_utf16)===rb.full_utf8&&x.source.slice(rb.current_span[0],rb.current_span[1])===rb.full_utf8);
 add("return_rank.no_new_rank_supplier",rb.full_utf8.includes("exact periodic_phase_rank c (p*(j+1)) j hReturn' hBound"));
 const dByName=new Map(x.declarations.map(r=>[r.name,r]));
 const phases=dByName.get("actual_supplied_window_stock_phases");
 add("supplied_phase.no_reselected_row",!phases.full_declaration.includes("obtain ⟨n"));
 add("supplied_phase.actual_forward_parent",phases.full_declaration.includes("actual_profile_forward_rank q L threshold ha c hc"));
 add("supplied_phase.pointwise_affine_supplier",phases.full_declaration.includes("actual_rank_preserving_stock_step q L threshold ha")&&phases.full_declaration.includes("(hWindow r (by omega))"));
 add("supplied_phase.exact_existing_stride",phases.full_declaration.includes("cycle_prefix_formula c p hReturn s k i"));
 const priorNames={actual_supplied_window_stock_phases:"supplied_window_stock_phases",actual_supplied_period_restores_reserve:"supplied_period_restores_reserve",actual_supplied_nondepleting_tail:"original_supplied_nondepleting_tail",actual_nondepleting_tail:"original_nondepleting_tail"};
 for(const [n,o] of Object.entries(priorNames)){
  const old=x.tailAPI.own_declarations.find(d=>d.name===o),cur=dByName.get(n);
  const oldRet=(old.result_type??old.return_type??old.full_type.slice(old.full_type.lastIndexOf(",")+1)).trim();
  const marker=old.full_header.indexOf(" :\n");
  add("conclusion."+n+".literal_old_result",cur.result_type.replace(/\s+/g," ")===oldRet.replace(/\s+/g," "));
 }
 const supplied=dByName.get("actual_supplied_nondepleting_tail").full_declaration,cofinal=dByName.get("actual_nondepleting_tail").full_declaration;
 add("same_n.period_induction",supplied.includes("(n+p*k) ih")&&supplied.includes("actual_supplied_period_restores_reserve q L threshold ha"));
 add("same_n.every_phase",supplied.includes("Realizes q L threshold (iterate profileSuccessor j c) 3 (n+j)"));
 add("same_n.all_signed_phases",supplied.includes("actualStock q L c n (s+p*k) i")&&supplied.includes("actualStock q L c n s i+(k : Int)*cycleStockShift c p i"));
 add("cofinal.one_starting_row",cofinal.split("obtain ⟨n,").length===2&&cofinal.includes("actual_cycle_stock_phases q L threshold ha c hc p hp hReturn 0 T (2*p+3)"));
 add("cofinal.original_row_equations",cofinal.includes("FoldedDecimal.nextColumns")&&cofinal.includes("FoldedDecimal.nextWidth")&&cofinal.includes("Reduced (actualRuns q L (n+j))"));
 add("cofinal.original_expansion",cofinal.includes("expand (actualRuns q L (n+j))=")&&cofinal.includes("halfWord (rows q L (n+j)) (fullWidth q L (n+j))"));
 add("measured_return_rewrite.retained",x.source.includes("unfold actualStock at hOnce\n      rw [hReturn] at hOnce\n      simpa only [iterate,Nat.add_zero] using hOnce"));
 for(const c of x.contracts){
  const p="contract."+c.qualified_name+".",w=x.suppliers[c.module];
  add(p+"whole_owner_hash",w&&pinEq(hash(w.raw),c.source));
  add(p+"full_owner_extent",w&&w.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
  add(p+"full_declaration_hash",pinEq(hash(c.full_declaration),c.declaration_identity));
  add(p+"header_hash",pinEq(hash(c.full_header),c.header_identity));
 }
 const closure=x.closure;const modules=new Map(closure.modules.map(r=>[r.module,r]));
 add("closure.counts",closure.modules.length===71&&closure.modules.filter(r=>r.object).length===54&&closure.modules.filter(r=>!r.object&&r.module!==closure.root).length===16);
 add("closure.root_identity",pinEq(modules.get(closure.root).source,x.sourcePin));
 for(const r of closure.modules){
  const p="closure."+r.module+".";
  add(p+"unique_topological_entry",closure.topological_order.filter(m=>m===r.module).length===1);
  add(p+"imports_precede_consumer",r.imports.every(m=>!m.startsWith("P196.")||modules.has(m)&&closure.topological_order.indexOf(m)<closure.topological_order.indexOf(r.module)));
  if(r.object){const q=x.qualified54.providers.find(z=>z.module===r.module);add(p+"original_scope_identity",q&&pinEq(r.source,q.source)&&pinEq(r.object,q.object)&&eq(r.imports,q.imports));}
  else add(p+"no_native_object_claim",r.object===null);
 }
 add("closure.all_reachable",(()=>{const seen=new Set();function visit(m){if(seen.has(m))return;seen.add(m);for(const i of modules.get(m).imports)if(i.startsWith("P196."))visit(i);}visit(closure.root);return seen.size===modules.size;})());
 add("addition.source_from_empty",x.addition.files[0].before_utf8===""&&x.addition.files[0].after_utf8===x.source);
 add("addition.driver_from_empty",x.addition.files[1].before_utf8===""&&x.addition.files[1].after_utf8===x.driver);
 return{schema:"P196_ACTUAL_NONDEPLETING_TAIL_AUTHOR_STATIC_CHECKS_V1",comparisons:rows.length,findings:rows.filter(r=>!r.pass),checks:rows,execution:{source:0,driver:0,provider:0,compiler:0,native:0,original_endpoint:0,refs:0,pure_JS_text_checks:true}};
};
