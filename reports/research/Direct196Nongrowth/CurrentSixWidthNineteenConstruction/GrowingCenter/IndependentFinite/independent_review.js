const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const X={signature,strip,split,project,parseLiteral,subst};

function independentPredecessors(target){
 const out=[],n=target.length;
 if(n===0)return [];
 let states=[{word:[],low:0,back:0}];
 for(let i=0;i<n;i++){
   const next=[];
   for(const s of states)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
     if(i===0&&a===0)continue;
     const ld=(a+s.low)%10,rd=(a+z)%10;
     if(Math.floor((a+z)/10)===s.back&&ld+rd===target[i])
       next.push({word:s.word.concat(a),low:Math.floor((a+s.low)/10),back:z});
   }
   states=next;
 }
 for(const s of states)out.push({word:s.word,clock:0});
 for(let a0=1;a0<=18;a0++){
   if(1+a0%10!==target[0])continue;
   let gs=[{word:[a0],low:Math.floor(a0/10),back:1,previous:a0}];
   for(let i=1;i<n;i++){
     const next=[];
     for(const s of gs)for(let a=0;a<=18;a++)for(let z=0;z<=1;z++){
       if(Math.floor((s.previous+z)/10)===s.back&&
          (a+s.low)%10+(s.previous+z)%10===target[i])
         next.push({word:s.word.concat(a),low:Math.floor((a+s.low)/10),back:z,previous:a});
     }
     gs=next;
   }
   for(const s of gs)if([0,1].some(z=>Math.floor((s.previous+z)/10)===s.back))out.push({word:s.word,clock:1});
 }
 return out;
}
function parseRankTree(source) {
 const at=source.indexOf("private def rankTree"),start=source.indexOf(":=",at)+2,end=source.indexOf("private def sixWidthConflict",start),text=source.slice(start,end);
 let p=0; const ws=()=>{while(/\s/.test(text[p]||""))p++;};
 function token(t){ws();if(!text.startsWith(t,p))throw Error("tree token "+t+" "+p);p+=t.length;}
 function nat(){ws();const m=/^\d+/.exec(text.slice(p));if(!m)throw Error("tree nat");p+=m[0].length;return Number(m[0]);}
 function word(){token("[");const a=[];ws();if(text[p]!=="]")for(;;){a.push(nat());ws();if(text[p]!==",")break;p++;}token("]");return a;}
 function tree(){ws();if(text.startsWith("RankTree.empty",p)){token("RankTree.empty");return null;}token("(");token("RankTree.node");const pivot=nat(),w=word(),rank=nat(),left=tree(),right=tree();token(")");return{pivot,word:w,rank,left,right};}
 const out=tree();ws();if(p!==text.length)throw Error("unparsed tree suffix");return out;
}
return function reviewGrowingL18FiniteAndCenters(i){
 const checks=[],findings=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=x=>JSON.stringify(x);
 function ck(id,ok,detail){if(!ok)throw Error(id+": "+JSON.stringify(detail));checks.push({id,pass:true,detail});}
 const pp=U.pin(i.source_packet_raw),tp=U.pin(i.source_transfer_raw);
 ck("input.packet",pp.git_blob==="507ddbc73232bfc962440cc1e3ab27b775bce453"&&pp.sha256==="6573c19f5e16e2964b9def9f34b331421d18ec44e27211673018938953dcc239"&&pp.bytes===4038039,pp);
 ck("input.transfer",tp.git_blob==="847b76e76e40b1c0ed10efcadc0eef8d1c69bc95",tp);
 const p=JSON.parse(i.source_packet_raw),tr=JSON.parse(i.source_transfer_raw),f={};
 ck("packet.identity",eq(p.source_pins,tr.source_pins)&&eq(tr.packet,{...pp,actual_created:true,full_readback_exact:true}),tr.packet);
 ck("packet.memberCount",Object.keys(p.files).length===31&&Object.keys(tr.complete31_member_pins).length===31,31);
 for(const n of Object.keys(p.files).sort()){
   const z=p.files[n],pin=U.pin(z.content);
   ck("member."+n,eq(pin,{bytes:z.bytes,sha256:z.sha256,git_blob:z.git_blob})&&eq(pin,tr.complete31_member_pins[n]),pin);
   f[n]=z.content;
 }
 const b=JSON.parse(f["BUILD_INPUTS.json"]),g=f["generic/OlderThirdGrowingCenterCuts.lean.txt"],a=f["actual/ActualElevenOlderThirdGrowingCenterObstruction.lean.txt"];
 const ga=f["generic/ImportedAudit.lean.txt"],gd=U.declarations(g),ad=U.declarations(a);
 const newPins={generic_source:U.pin(g),generic_audit:U.pin(ga),actual_source:U.pin(a),actual_audit:U.pin(f["actual/ImportedAudit.lean.txt"])};
 for(const[k,id]of Object.entries({generic_source:"b99cd4ee94c10a64b21f98c73852e2db5a5793fb",generic_audit:"9ab2c01a74cdfaebe60850cb54347572b1bfeda7",actual_source:"e101eef738e61daeaac92cfc4fcda997485d5c17",actual_audit:"8c97571fdcc53e438a0c724fb807df9c2808d016"}))ck("newPin."+k,newPins[k].git_blob===id,newPins[k]);
 const peer=JSON.parse(f["context/PARENT_INDEPENDENT_REVIEW.json"]),sixPeer=JSON.parse(f["context/SIX_RANK_INDEPENDENT_REVIEW.json"]);
 ck("reused1714.identity",U.pin(f["context/PARENT_INDEPENDENT_REVIEW.json"]).git_blob==="b5bc74d516051159f1316b73482d87caa71458e4",U.pin(f["context/PARENT_INDEPENDENT_REVIEW.json"]));
 ck("reused1714.scope",peer.passed===1714&&peer.findings_count===24&&peer.status==="PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING"&&peer.qualification.native===0,{passed:peer.passed,findings:peer.findings_count,native:peer.qualification.native});
 ck("reused1714.source",eq(peer.current_source,U.pin(f["context/PARENT_SOURCE.lean.txt"]))&&U.pin(f["context/PARENT_SOURCE.lean.txt"]).git_blob==="c39704f7a1331a7c0352b27af69c39c8b53f0686",peer.current_source);
 ck("reused1766.identity",U.pin(f["context/SIX_RANK_INDEPENDENT_REVIEW.json"]).git_blob==="f7438a8459922d93026814de90d217314dcb84f4",U.pin(f["context/SIX_RANK_INDEPENDENT_REVIEW.json"]));
 ck("reused1766.scope",sixPeer.passed===1766&&sixPeer.findings_count===25&&sixPeer.qualification.native===0,{passed:sixPeer.passed,findings:sixPeer.findings_count});
 ck("reused1766.source",eq(sixPeer.generic.source,U.pin(f["context/SIX_RANK_SOURCE.lean.txt"]))&&U.pin(f["context/SIX_RANK_SOURCE.lean.txt"]).git_blob==="671d30818a30245c46fa460c99714bbbb3bd8c4c",sixPeer.generic.source);
 const oldD=U.declarations(f["context/SIX_RANK_SOURCE.lean.txt"]);
 for(const n of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"])ck("reuse.helper."+n,gd[n].text===oldD[n].text,U.pin(gd[n].text));
 ck("generic.onlyImport",eq(g.match(/^import .*$/gm),["import P196.Direct196Nongrowth.OlderThirdSixPrefixHistoryCuts"]),g.match(/^import .*$/gm));
 const ap=b.accepted_api_sources,expectedApis={"P196.Agent104P620Witness.PrefixInverse":"c9ba79545ec486297946c418014190f1e6f3a1f0","P196.Agent104P620Witness.ActualPrefix":"bcdcd5c2d41de5dc14e9edb7ae10ab5f63494647","P196.Agent104P620Witness.PrefixCertificate":"ad2f0d745b82ac796e7008894254f753ee396817","P196.Foundations.LychrelDigitSums":"8a865176625283648a8a20dd2411ed77670eb0a2"};
 for(const[n,id]of Object.entries(expectedApis))ck("api."+n,U.pin(ap[n].text).git_blob===id,U.pin(ap[n].text));
 const inv=ap["P196.Agent104P620Witness.PrefixInverse"].text,cert=ap["P196.Agent104P620Witness.PrefixCertificate"].text,actualApi=ap["P196.Agent104P620Witness.ActualPrefix"].text,foundation=ap["P196.Foundations.LychrelDigitSums"].text;
 ck("api.inverseDomains",inv.includes("(List.range 19).flatMap")&&inv.includes("(List.range 2).flatMap")&&inv.includes("(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"),"19 coefficients, binary reflected carries, positive first coefficient, both clocks");
 ck("api.delayedTerminal",inv.includes("| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []"),"The final delayed growing carry is checked");
 ck("api.checkedFullInverse",cert.includes("(pred p).all (checkBelow tree r)")&&cert.includes("tree.All (fun p r => checkRow tree pred p r = true)"),"Every node consumes the entire executable inverse");
 ck("api.strictRank",cert.includes("| some s => decide (s < r)"),"Strict rank decrease");
 ck("api.semanticActual",actualApi.includes("theorem actual_mem_prefixPredecessors")&&actualApi.includes("(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)"),"Actual width≥k supplies the complete local relation");
 const dataRows=JSON.parse(f["data/RANK_ROWS.json"]),dataCuts=JSON.parse(f["data/CUT_ROOTS.json"]),dataQuads=JSON.parse(f["data/CORRELATED_QUADRUPLES.json"]),dataCenters=JSON.parse(f["data/CENTER_WITNESSES.json"]);
 ck("data.rows",eq(dataRows,b.rank_nodes),{rows:dataRows.length});
 ck("data.cuts",eq(dataCuts,b.cut_roots),{roots:dataCuts.length});
 ck("data.quads",eq(dataQuads,b.quadruples),{quadruples:dataQuads.length});
 ck("data.centers",eq(dataCenters,b.center_rows),{witnesses:dataCenters.length});
 const roots=X.parseLiteral(g,"cutRoots"),tree=parseRankTree(g),nodes=[];
 function traverse(t){if(!t)return;traverse(t.left);nodes.push(t);traverse(t.right);}
 traverse(tree);
 const rowMap=new Map(dataRows.map(r=>[key(r.word),r])),nodeMap=new Map(nodes.map(n=>[key(n.word),n]));
 ck("rank.uniqueNodes",nodes.length===88&&nodeMap.size===88&&rowMap.size===88,88);
 ck("rank.roots",roots.length===32&&new Set(roots.map(key)).size===32&&eq(roots,dataCuts),roots);
 function lookup(w){const code=w.reduce((x,d)=>19*x+d,1);let n=tree;while(n){if(code<n.pivot)n=n.left;else if(n.pivot<code)n=n.right;else return eq(w,n.word)?n.rank:null;}return null;}
 const norm=x=>[...new Set(x.map(key))].sort(),newRows=[];let edgeCount=0;
 for(let n=0;n<nodes.length;n++){
   const z=nodes[n],r=rowMap.get(key(z.word)),pred=independentPredecessors(z.word),words=pred.map(y=>y.word);
   ck("rank.node."+n,!!r&&r.rank===z.rank&&z.pivot===z.word.reduce((a,d)=>19*a+d,1)&&lookup(z.word)===z.rank,{word:z.word,rank:z.rank,pivot:z.pivot});
   ck("rank.completePredecessors."+n,eq(norm(words),norm(r.predecessors)),{word:z.word,computed:pred,declared:r.predecessors});
   ck("rank.widthConflict."+n,z.word.length===6&&[0,1,2].some(j=>z.word[j]!==z.word[5-j]),{word:z.word,width6_symmetry_conflicts:[0,1,2].filter(j=>z.word[j]!==z.word[5-j])});
   for(const w of JSON.parse("["+norm(words).join(",")+"]")){const child=nodeMap.get(key(w));ck("rank.edge."+n+"."+key(w),!!child&&lookup(w)===child.rank&&child.rank<z.rank,{parent:z.word,parent_rank:z.rank,child:w,child_rank:child?.rank});edgeCount++;}
   const decl=gd["checked_node_"+n];
   ck("rank.LeanNode."+n,!!decl&&decl.text.includes("checkRow rankTree SevenColumn.prefixPredecessors "+key(z.word)+" "+z.rank+" = true := by\n  decide"),decl?U.pin(decl.text):null);
   newRows.push({word:z.word,rank:z.rank,pivot:z.pivot,complete_predecessors:pred,width6_conflict:true});
 }
 ck("rank.counts",edgeCount===58&&Math.max(...nodes.map(x=>x.rank))===3,{nodes:88,edges:edgeCount,max_rank:3});
 const index=new Map(nodes.map((r,n)=>[key(r.word),n]));
 function assembly(t){return t?"⟨"+assembly(t.left)+", checked_node_"+index.get(key(t.word))+", "+assembly(t.right)+"⟩":"True.intro";}
 const expectedAssembly="by\n  unfold CheckedRows rankTree\n  exact "+assembly(tree);
 ck("rank.fullTreeAssembly",gd.checked_rows.body.trim()===expectedAssembly, {body:U.pin(gd.checked_rows.body),all88:true});
 ck("rank.allWidthsClaim",gd.checked_widths.text.includes("rankTree.All (fun w _r => w.length = 6 ∧ sixWidthConflict w = true) := by\n  decide"),gd.checked_widths.text);
 ck("rank.allInitialsClaim",gd.checked_initials.text.includes("cutRoots.all (fun w => checkInitial rankTree 3 w) = true := by\n  decide"),gd.checked_initials.text);
 for(let n=0;n<roots.length;n++)ck("rank.root."+n,lookup(roots[n])!==null&&lookup(roots[n])<=3,{word:roots[n],rank:lookup(roots[n])});
 const sig=X.signature(g,"numeric_after_four_excludes"),aud=X.signature(ga,"",true);
 ck("generic.full8",eq(U.args(sig.header,"numeric_after_four_excludes"),["n","t","hn","ht","d","L","hd","hL"]),U.args(sig.header,"numeric_after_four_excludes"));
 ck("generic.publicDomain",sig.binders.includes("(hn : 0 < n) (ht : 4 ≤ t)")&&sig.binders.includes("(hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)"),sig.header);
 ck("generic.auditExact",sig.binders===aud.binders&&aud.result===sig.result.replace("cutRoots",key(roots)),aud.header);
 ck("generic.actualRankApplication",gd.numeric_after_four_excludes.body.includes("rankTree checked_rows checked_widths n hn t d L r hd hL hRank")&&gd.numeric_after_four_excludes.body.includes("checkInitial_sound hAt"),gd.numeric_after_four_excludes.body);
 ck("generic.onlyNewEndpoint",Object.values(gd).filter(d=>/^theorem /.test(d.text)).length===1,"one generic public theorem");
 ck("generic.noShortcut",!/\b(sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(g),"No placeholder or untrusted native tactic");
 const priorTriples=X.parseLiteral(f["context/PARENT_SOURCE.lean.txt"],"twentyTriples");
 ck("expansion.parent20Literal",priorTriples.length===20&&eq(priorTriples,b.twenty_triples),priorTriples);
 const cutoff=new Set(roots.map(key)),incoming=[];
 priorTriples.forEach((p,n)=>{const ps=independentPredecessors(p[2]);ck("expansion.parentRow."+n,ps.every(z=>z.word.length===6),{triple:p,complete_q18:ps});ps.forEach(z=>incoming.push({quadruple:[...p,z.word],q18_clock:z.clock,excluded:cutoff.has(key(z.word))}));});
 const allUnique=new Map(incoming.map(r=>[key(r.quadruple),r]));
 ck("expansion.complete54",incoming.length===54&&allUnique.size===54,{occurrences:incoming.length,distinct:allUnique.size});
 const removed=incoming.filter(x=>x.excluded),surv=incoming.filter(x=>!x.excluded),qs=X.parseLiteral(a,"twentyTwoQuadruples");
 ck("expansion.exact32Removed",removed.length===32&&eq(norm(removed.map(x=>x.quadruple[3])),norm(roots))&&removed.every(x=>x.q18_clock===1),{removed:removed.length,unique_words:new Set(removed.map(x=>key(x.quadruple[3]))).size,all_growing:true});
 ck("expansion.exact22Remaining",surv.length===22&&eq(norm(surv.map(x=>x.quadruple)),norm(qs))&&eq(qs,dataQuads),{surviving:surv.length,literal_quadruples:qs});
 ck("expansion.noDuplicateQuad",new Set(qs.map(key)).size===22,22);
 ck("expansion.all_q18_NG",surv.every(x=>x.q18_clock===0),"All22 inverse candidates have clock0; formal actual clock derivation is reviewed separately by Root");
 ck("expansion.LeanCompletenessClaim",ad.incoming_quadruples.text.includes("twentyTriples.all")&&ad.incoming_quadruples.text.includes("(SevenColumn.prefixPredecessors p.2.2).all")&&ad.incoming_quadruples.text.includes("w ∉ OlderThirdGrowingCenterCuts.cutRoots →")&&ad.incoming_quadruples.text.includes("(p.1,p.2.1,p.2.2,w) ∈ twentyTwoQuadruples"),ad.incoming_quadruples.text);
 const witnesses=[];let ng=0,gg=0;
 qs.forEach((q,n)=>{
   const kind=q[1][0]===5?"NG":"GG";
   const clockFrame=kind==="NG"?[5,2,1]:[9,18,9];
   ck("center.outer."+n,q[0][0]===10&&eq(q.slice(1).map(w=>w[0]),clockFrame),{quadruple:q,kind,outer:q.map(w=>w[0])});
   const widths=kind==="NG"?[11,11,11,11]:[11,10,9,9];
   const usedCenters=kind==="NG"?[5,5,5,5]:[5,null,null,4];
   const odd=kind==="NG"?q.flatMap((w,j)=>w[5]%2===1?[j]:[]):q[3][4]%2===1?[3]:[];
   ck("center.oddWitness."+n,odd.length>0&&odd.every(j=>usedCenters[j]!==null&&usedCenters[j]===widths[j]-1-usedCenters[j]&&usedCenters[j]<widths[j]&&q[j][usedCenters[j]]%2===1),{kind,widths,used_centers:usedCenters,odd_positions:odd});
   const data=dataCenters.find(z=>eq(z.quadruple,q));
   ck("center.declaredWitness."+n,!!data&&data.kind===kind&&eq(data.center_indices,usedCenters)&&eq(data.obstruction,odd)&&data.valid===true,data);
   for(const j of odd)ck("center.contradiction."+n+"."+j,2*usedCenters[j]+1===widths[j]&&q[j][usedCenters[j]]%2!==0,{position:j,width:widths[j],index:usedCenters[j],coefficient:q[j][usedCenters[j]],Admissible_required_mod2:0,actual_mod2:1});
   if(kind==="NG")ng++;else gg++;
   witnesses.push({quadruple:q,kind,conditional_widths:widths,used_centers:usedCenters,odd_positions:odd,scope:"Parity after the stated width identifications; canonical joins remain Root's composition review"});
 });
 ck("center.completeKinds",ng===12&&gg===10,{NG:ng,GG:gg,total:ng+gg});
 ck("center.FoundationParity",foundation.includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"),"Exact fifth Admissible conjunct");
 const centerText=ad.center_forms.text;
 ck("center.LeanFiniteStatement",centerText.includes("p.1[5]! % 2 = 1 ∨ p.2.1[5]! % 2 = 1")&&centerText.includes("p.2.2.1[5]! % 2 = 1 ∨ p.2.2.2[5]! % 2 = 1")&&centerText.includes("p.2.2.2[4]! % 2 = 1"),centerText);
 const actualBody=ad.actual196_older_third_growing_center_obstruction.body;
 const parityFragments=["hAU.2.2.2.2 5","hA16.2.2.2.2 5","hA17.2.2.2.2 5","hA18.2.2.2.2 5","hA18.2.2.2.2 4","(show (5 : Nat) = 11-1-5 from by decide)","(show (4 : Nat) = 9-1-4 from by decide)","(hCU.symm.trans hOddU)","(hC16.symm.trans hOdd16)","(hC17.symm.trans hOdd17)","(hC18.symm.trans hOdd18)"];
 parityFragments.forEach((s,n)=>ck("center.actualParityFragment."+n,actualBody.includes(s),s));
 ck("center.fiveDirectContradictions",(actualBody.match(/exact \(by decide : \(0 : Nat\) ≠ 1\)/g)||[]).length===5,"Four NG center choices plus one GG q18 center");
 ck("center.noLargeContextOmega",!actualBody.includes("omega"),"Parity is exact equality transport; actual24 bridge itself remains a separate review");
 ck("center.widthOnlyConditional",actualBody.includes("intro hL18")&&ad.u_width_at_current_eighteen.text.includes("(hL : L = 18) : U0 = 11"),ad.u_width_at_current_eighteen.text);
 findings.push(...[
 "Scoped independent verdict covers only the new full8 rank supplier, complete54-to22 expansion, and all22 center-parity witnesses.",
 "Root retains the actual24 SAME-q18 bridge, original public-type, and complete actual-audit review; this report does not claim that separate verdict.",
 "The existing1714+24 R1 and1766+25 six-rank authorities are bound byte-exactly; neither certificate suite is rerun.",
 "All88 new nodes are parsed from the actual Lean RankTree, with exact pivots, whole-word lookups, and source-level checked-row assembly.",
 "Every new node's complete predecessor set is recomputed with both clock branches and the delayed growing terminal condition.",
 "All58 predecessor edges occur in the tree and strictly decrease rank; every node has rank at most3.",
 "All32 literal cut roots look up at rank≤3; positive-start canonical time≥4 therefore contradicts the reused numeric rank theorem.",
 "Every node has the six-width symmetry conflict required by the unchanged width transport; no blanket width-six exclusion is introduced.",
 "The generic full8 audit expands exactly the32 roots and preserves all public arguments and time/width hypotheses.",
 "All20 existing correlated triples are retained during complete next-predecessor expansion; they yield exactly54 distinct quadruples.",
 "Exactly32 growing q18 possibilities match the32 cut roots, leaving all22 correlated nongrowing q18 possibilities.",
 "The22 survivors include12 equal-width parent-clock cases and10 two-growth cases; no alternate F5 row is selected.",
 "Conditional L=18 widths are11/11/11/11 in the first case and11/10/9/9 in the second, as consumed by the parity argument.",
 "Every equal-width row has an odd fifth coefficient at one of the four width-eleven centers.",
 "Every two-growth row has an odd fourth coefficient in q18 at width9; the witness table need not list unused centers.",
 "All five formal parity contradictions use the exact Admissible center field and zero-to-one equality transport.",
 "These are prefix overapproximations and necessary exclusions, not assertions that the22 rows form complete admissible actual histories.",
 "No source correction, host/native execution, provider-original acquisition, controller change, ref action, or admission occurs."
 ]);
 return{schema:"p196-growing-L18-scoped-independent-review-v1",status:"PASS_INDEPENDENT_NEW_FINITE_CERTIFICATE_AND_CENTER_PARITY_NATIVE_PENDING",passed:checks.length,findings_count:findings.length,scope:{generic_full_endpoint:1,generic_public_arguments:8,actual_blocks:["twentyTwoQuadruples","incoming_quadruples","center_forms","conditional center-parity proof fragments"],actual24_composition_and_full_audit:"SEPARATE_ROOT_REVIEW_NOT_CLAIMED",old1714_reexecuted:false,old1766_reexecuted:false},packet:pp,transfer:tp,source_pins:newPins,generic_contract:{complete_header:sig.header,complete_literal_audit:aud.header},reused:{parent_report:U.pin(f["context/PARENT_INDEPENDENT_REVIEW.json"]),six_rank_report:U.pin(f["context/SIX_RANK_INDEPENDENT_REVIEW.json"]),helper_copies:["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"].map(n=>({name:n,pin:U.pin(gd[n].text)}))},certificate:{nodes:88,edges:58,max_rank:3,roots,complete_rows:newRows},expansion:{parent_triples:priorTriples,complete54:incoming,surviving22:qs,removed32:removed,clock_counts:{NG:ng,GG:gg}},center_witnesses:witnesses,checks,findings,qualification:{source_only:true,current_source_changed:false,native:0,host:0,provider_original:0,controller:0,ref:0,admission:0,fixed15_full18_unchanged:true}};
};