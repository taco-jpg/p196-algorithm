function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}





function review(F,pin) {
 const EXPECTED={"publication":{"bytes":1820,"sha256":"b6e2d4be3fbe106b3289a2a00e740bb78d6529793c2f1261cb933871fd55a576","blob":"272312c5c6ed2dc49a9dd2414ca9825c863daa37"},"original_peer_map":{"bytes":2737,"sha256":"eefa7fa2ba42abb48690093d2bb2d96dc0acf27f7813df0f2d7ad7953399697b","blob":"a6ac6e72fcb6be2f750c97d7fcefc4383254d82c"},"original_peer_report":{"bytes":10054,"sha256":"e4749d76c33b988767e02be0ded1bd6fa9039aec9e8030a9af8f0a7d845e7ddd","blob":"9c506b2a9bf965c2b82e28ce2edab042bf1d5e40"},"original_source":{"bytes":9001,"sha256":"6563c428dd2cad992b76c3c42dd60e687b154cbc0ea35ada8a610ce1275c5fb9","blob":"52f87078eb48ca445d4baea1eeec920805d8db90"},"unchanged_audit":{"bytes":1202,"sha256":"f70269212e77c57c1e6ab6a0a8ed108a30ca94a941dd40dd83eb45fe8c75d7e7","blob":"ac0a174ad78a47a4e7ca0da3ee4d918e9292c1f8"},"selected_source":{"bytes":9007,"sha256":"c09246d023a083dc4dcd7622be360733970974a080cb53c335e4284b373eca43","blob":"f30c7ed6e9988990daab7245220fc0011ada9ef0"},"selected_plan":{"bytes":707100,"sha256":"7531cf2195619f816056bd74cd0f2b2874e73bdccd293af05f8b76b22a46a045","blob":"558f1abbfc1f39becf34b4742527ed500bcfdbb7"},"patch":{"bytes":364,"sha256":"b49b5f2b15c09662a5c792e264671bb299d2e96c73c4e14da71be975612e255d","blob":"fbccfe58d603c644e014abbf7dec4fe45b5bdbb0"},"repair":{"bytes":3033,"sha256":"c45d125852f3a31a3ebe8584815e19fdeb246eb9d4eb9119da71a13d42dea48c","blob":"546a9de91b1be985a10a4ad40333d9671bc65f03"},"original_outcome":{"bytes":6952,"sha256":"6cc2cee4618d2ce90ec3d4550d1f53e3d3e87b1aa74f4a65f71c8054f48c1428","blob":"3fd92a9c0ab90785feb3791c4abec8848f05e3b6"},"original_action":{"bytes":1411,"sha256":"14c9f19c36389d518afb2b55b67053aebac71983672b15da8320e57079ba2e6d","blob":"4309822e245145cfcbc1b9de6d3bb5589f21fb60"},"original_log":{"bytes":1464,"sha256":"6ad7611fd4393c09f725ddca22ee52ce07b88099eae9e3573db323d842329375","blob":"3be24097558108133135fc10fd918ad3b8939766"},"original_plan":{"bytes":706753,"sha256":"97dfd9fc965f76b6ddbf4644e75d899069ac973227270a7eb6d162986c0c7615","blob":"09701c9a3a79b75fcc3942cdf3d72fd1923c5326"}};
 const checks=[];
 function need(name,pass){checks.push({name,pass:!!pass});}
 const j=k=>JSON.parse(F[k]);
 const identity=x=>({bytes:x.bytes,sha256:x.sha256,blob:x.git_blob??x.blob});
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>equal(identity(a),identity(b));
 const count=(s,x)=>s.split(x).length-1;
 const old=F.original_source,selected=F.selected_source,audit=F.unchanged_audit;
 const oldPlan=j("original_plan"),newPlan=j("selected_plan"),repair=j("repair");
 const fullMap=j("original_peer_map"),fullReport=j("original_peer_report");
 const outcome=j("original_outcome"),action=j("original_action"),log=F.original_log;
 for(const [k,e] of Object.entries(EXPECTED)) need("whole byte/SHA/Git identity "+k,same(pin(F[k]),e));
 need("source grows by exactly six UTF8 bytes",pin(selected).bytes-pin(old).bytes===6);
 const anchor="  rw [sourceA,sourceB,A1,B12]\n",insert="  rfl\n";
 need("unique exact anchor in each whole source",count(old,anchor)===1&&count(selected,anchor)===1);
 need("exact whole forward insertion",old.replace(anchor,anchor+insert)===selected);
 need("exact whole inverse deletion",selected.replace(anchor+insert,anchor)===old);
 const before=old.indexOf(anchor)+anchor.length,after=selected.indexOf(anchor)+anchor.length;
 need("whole source prefix literal",old.slice(0,before)===selected.slice(0,after));
 need("whole source suffix literal",old.slice(before)===selected.slice(after+insert.length));
 const helper="private theorem three_five_zero_nongrowing_prefix";
 const end="\nprivate theorem six_ten_zero_nongrowing_source";
 const getBlock=s=>s.slice(s.indexOf(helper),s.indexOf(end,s.indexOf(helper)));
 const ob=getBlock(old),nb=getBlock(selected);
 need("exact existing private helper conclusion",ob.includes("(s : List Nat) (tail : NoOverflow [3,5,0] s 0 0) :\n    s.take 2=[1,12] := by"));
 need("private helper signature unchanged",ob.slice(0,ob.indexOf(":="))===nb.slice(0,nb.indexOf(":=")));
 need("rfl closes only the private helper tail",nb===ob.replace(anchor,anchor+insert)&&nb.trimEnd().endsWith("rw [sourceA,sourceB,A1,B12]\n  rfl"));
 const publicOffset=s=>s.search(/^theorem /m);
 need("complete public suffix unchanged",old.slice(publicOffset(old))===selected.slice(publicOffset(selected)));
 const headers=s=>[...s.matchAll(/^theorem [\s\S]*?(?=:=)/gm)].map(m=>m[0]);
 need("all three complete public types unchanged",headers(old).length===3&&equal(headers(old),headers(selected)));
 const lines=(s,re)=>[...s.matchAll(re)].map(m=>m[0]);
 need("all imports unchanged",equal(lines(old,/^import .+$/gm),lines(selected,/^import .+$/gm)));
 need("all elaboration options unchanged",equal(lines(old,/^set_option .+$/gm),lines(selected,/^set_option .+$/gm)));
 need("all private alias names unchanged",equal(lines(old,/^macro .+$/gm),lines(selected,/^macro .+$/gm)));
 need("no new predicates",!/^def /m.test(old)&&!/^def /m.test(selected)&&newPlan.target.definition_signatures===0);
 need("selected whole audit matches original peer/failure/repair",same(pin(audit),fullMap.candidate.audit)&&same(pin(audit),outcome.audit)&&same(pin(audit),repair.unchanged_audit));
 const endpoints=outcome.endpoints;
 const prints=s=>[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 const ns="Direct196Overflow.BThirteenZeroTwoExclusion";
 need("source namespace remains explicit and literal",equal(lines(old,/^(?:namespace|end) .+$/gm),["namespace "+ns,"end "+ns])&&equal(lines(old,/^(?:namespace|end) .+$/gm),lines(selected,/^(?:namespace|end) .+$/gm)));
 need("all three source and audit endpoints literal",endpoints.length===3&&equal(prints(old),prints(selected))&&equal(prints(old).map(x=>ns+"."+x),endpoints)&&equal(prints(audit),endpoints));
 need("full3 audit typed assertions retained",count(audit,"#check (")===3&&newPlan.target.full_theorem_assertions===3&&newPlan.target.axiom_endpoint_count===3);
 need("all127 provider records literal",Object.keys(oldPlan.providers).length===127&&equal(oldPlan.providers,newPlan.providers));
 const restored=JSON.parse(F.selected_plan);restored.status=oldPlan.status;restored.target.source=oldPlan.target.source;delete restored.prior_failed_source;
 need("whole plan inverse limited to source/status/prior-failure binding",equal(restored,oldPlan));
 need("source-only repair status explicit",newPlan.status==="SOURCE_ONLY_EXACT_LIST_TAKE_REPAIR_NATIVE_PENDING");
 need("selected and prior source plan pins exact",same(newPlan.target.source,pin(selected))&&same(newPlan.prior_failed_source,pin(old)));
 need("repair record source/audit/patch/selected-plan pins exact",same(repair.original_source,pin(old))&&same(repair.selected_source,pin(selected))&&same(repair.unchanged_audit,pin(audit))&&same(repair.patch,pin(F.patch))&&same(repair.selected_plan,pin(F.selected_plan)));
 const p=F.patch.split("\n");
 need("unified patch has only one added proof line",equal(p.filter(x=>x.startsWith("+")&&!x.startsWith("+++")),["+  rfl"])&&p.filter(x=>x.startsWith("-")&&!x.startsWith("---")).length===0);
 need("unified patch exact hunk sizes",F.patch.includes("@@ -80,6 +80,7 @@"));
 const oldLines=old.split("\n"),newLines=selected.split("\n");
 const hunk=p.slice(p.indexOf("@@ -80,6 +80,7 @@")+1).filter(x=>x.startsWith(" ")||x.startsWith("+"));
 need("patch old hunk matches original physical lines",equal(hunk.filter(x=>!x.startsWith("+")).map(x=>x.slice(1)),oldLines.slice(79,85)));
 need("patch new hunk matches selected physical lines",equal(hunk.map(x=>x.slice(1)),newLines.slice(79,86)));
 need("original whole peer exact candidate identities",same(fullMap.candidate.source,pin(old))&&same(fullMap.candidate.audit,pin(audit))&&same(fullMap.candidate.dependency_plan,pin(F.original_plan)));
 need("original full peer89/0+16 retained",fullMap.counts.executed_static_checks===89&&fullMap.counts.static_failures===0&&fullMap.counts.substantive_assessments===16&&fullReport.summary.executed_static_checks===89&&fullReport.summary.static_failures===0&&fullReport.summary.substantive_assessments===16);
 need("original independent roles retained",fullReport.source_author==="/root"&&fullReport.reviewer==="/root/issue_frontier");
 need("original peer report full identity in map",same(fullMap.files.find(x=>x.path==="review.json"),pin(F.original_peer_report)));
 need("actual failure remains unaccepted",outcome.status==="FAILED_PRESERVED"&&!("object" in outcome));
 need("failure original source and unchanged audit pinned",same(outcome.source,pin(old))&&same(outcome.audit,pin(audit)));
 need("one original failed strict action literal",outcome.actions.length===1&&equal(outcome.actions[0],action)&&action.name==="strict-build"&&action.status==="failed"&&action.exit_code===1&&action.wall_timeout===false);
 need("failure exact log digest",action.log_sha256===pin(log).sha256);
 need("one logged unsolved goal and exact definitional residual",count(log,"error: unsolved goals")===1&&log.includes("⊢ List.take 2 (1 :: 12 :: _s2) = [1, 12]"));
 need("original sorryAx prints retained as failed evidence",count(log,"sorryAx")===3);
 need("repair failure/action/log pins exact",same(repair.original_failure,pin(F.original_outcome))&&same(repair.original_strict_action,pin(F.original_action))&&same(repair.original_strict_log,pin(F.original_log)));
 need("no retry acceptance claimed by repair",repair.native_retry_actions===0&&repair.public_statements_changed===false&&repair.proof_policy_unchanged===true);
 need("new insertion contains only definitional closure tactic",insert==="  rfl\n"&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(insert));
 const publication=j("publication");
 need("publication binds all seven current repair/failure bodies",publication.rows.length===7&&equal(publication.rows.map(x=>x.git_blob),["selected_source","selected_plan","patch","repair","original_outcome","original_action","original_log"].map(k=>pin(F[k]).blob)));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.thirteen-zero-two.list-take-independent-delta-checks.v1",status:failed.length?"FINDINGS":"PASS_NARROW_DELTA_SOURCE_ONLY",reviewer:"/root/lean_environment/retained169_scope_check",source_and_repair_author:"/root",summary:{passed:checks.length-failed.length,failed:failed.length,whole_input_bodies:Object.keys(EXPECTED).length},checks,failures:failed,selected_source:pin(selected),original_source:pin(old),unchanged_audit:pin(audit),original_whole_peer:pin(F.original_peer_map),scope:{inserted_bytes:6,full_theorem_assertions:3,predicates:0,axiom_endpoints:3,providers:127,p196_nodes:128},actions:{native:0,proof_replay:0,whole_mathematical_review_repeated:false,candidate_edits:0,provider_object_reads:0,host_calls:0}};
}
