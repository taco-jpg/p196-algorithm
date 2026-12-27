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
const EXPECTED={
  "generic_packet": {
    "bytes": 1168115,
    "sha256": "f981afe4824fcbad2b2f9d423c59d9c1099f85475fbb20ad2600ec46888b9f73",
    "git_blob": "3abc6eb5910179e4dbca499e023c45b711e052ad"
  },
  "generic_reproduction": {
    "bytes": 2041,
    "sha256": "95d335150b26048a3151757ddba1ee1d7e71828a430b5905924c59b61292bd8b",
    "git_blob": "b1edc5257b0ef03054c682a541b6afc794b728bf"
  },
  "actual_source": {
    "bytes": 25049,
    "sha256": "2378fd2dccd7af8c823af94a53b4b03bb697114a8f955ef3e44f5fe027c14fa0",
    "git_blob": "028258894e0d49bf831e2ce817dc939b350f2cc7"
  },
  "actual_audit": {
    "bytes": 29041,
    "sha256": "fa1667da0fab940597d28c6a0fe13e837fbd3d91f99b59d0775076512e9616f1",
    "git_blob": "a4ccc8a6b242805a90621f4f675f381d5af743a6"
  },
  "rank3_source": {
    "bytes": 27752,
    "sha256": "313c25ca7c85cdb7568a65aba513474a005da340b6784ad9d09974dc89ae1d43",
    "git_blob": "f853e2a17e1f255c2846b741788ec3c0c0a6379d"
  },
  "rank3_audit": {
    "bytes": 27399,
    "sha256": "12e48420d51a09434203ed12b0d5a84fe8969616b65c63a1388e0d7d459b5f4d",
    "git_blob": "7a6de9218dc676a1a9bb0e8475a6f8dec2f5fd72"
  },
  "rank3_review": {
    "bytes": 154458,
    "sha256": "5543a69bbf12b195aeed8418b35d7beaeb61e7db6ff22453f5228e7ca574c59a",
    "git_blob": "dfe27eea5fd9d84a44cb9e510e055df92722f0a6"
  },
  "rank3_reproduction": {
    "bytes": 5461,
    "sha256": "6d06facd3fe7f2326009e9d9d4aa3984c24db996c96f749a145433cda2114661",
    "git_blob": "6472c197f6660ecea7511f5068de6911a0a88174"
  },
  "combined_source": {
    "bytes": 8946,
    "sha256": "6dcf02a313ee0ebc40e88b1d8e34686b392ac4feb604f7a7415afb6d44e6decf",
    "git_blob": "d61f584364be87bc2f2a6a13466671151847b47b"
  },
  "combined_audit": {
    "bytes": 10278,
    "sha256": "a67e0bb7976cc9813674818f5467d6c5bd4567806bc65b45d98107761ea38393",
    "git_blob": "8cdaae0540111c832b6f8874c896556254efbcf4"
  },
  "combined_review": {
    "bytes": 102530,
    "sha256": "bec5ab444b45adc1da0e0ec40a468a207eb35cd6197f9a8c9504ac63adb2adce",
    "git_blob": "df5dc931469ed4650d6f1b788b42f32d92a626f4"
  },
  "older_forks_source": {
    "bytes": 11170,
    "sha256": "f5a447f7b7cd7a8628e6599fef8043191b1441802826ad6fba9fb15e20786c46",
    "git_blob": "d067bee0694afb3281454df90e9d1fd12998c798"
  },
  "actual_packet": {
    "bytes": 5078,
    "sha256": "1d1031ab0b04243988ac46600854de1902c8832cadbc83755f86a48bae1f96bb",
    "git_blob": "0490d2080b4304b8cd7c01bdef038702e6bed985"
  },
  "actual_author_report": {
    "bytes": 8658,
    "sha256": "27a483d9c98df256eda290df5f29f554cdd0244a9c50d217a31089cc64b56059",
    "git_blob": "a59d1b00e9368b727e8995f659bb6bc5ab9908c5"
  },
  "actual_reproduction": {
    "bytes": 2799,
    "sha256": "ea5fb617770130a4af334a2d9d220cebb7bbde1236e3caf1a943ef85d3b910eb",
    "git_blob": "80501938fb2af81e08990bbf8e9f123d75898e79"
  }
};
const HARNESS_HISTORY={
  "schema": "p196-exclusion-review-harness-history-v1",
  "entries": [
    {
      "schema": "p196-exclusion-review-harness-correction-v1",
      "failed_check": "Error: Independent check: Same original24 domain for both actual endpoints",
      "failed_checker": {
        "bytes": 39107,
        "sha256": "ea14e21cbbd81ad44c28ad97239718be6d982a27c8d73eec3571123ed829cda4",
        "git_blob": "6c9c3a662ce5a6af292c28291d359b6904e9e919",
        "created": true,
        "whole_readback_exact": true
      },
      "cause": "The checker required byte-identical caller binder whitespace against the older combined source. The new two24 endpoints and rank3 parent are byte-identical; the older combined source groups three binder lines differently.",
      "correction": "Keep exact comparison with the rank3 parent; compare the same full typed binders against the older combined source after whitespace normalization. All24 argument names and every binder type remain exact.",
      "source_change": false,
      "native": 0
    },
    {
      "failed_check": "Error: Independent check: Full literal audit application and axiom directive 4",
      "failed_checker": {
        "bytes": 40408,
        "sha256": "80d7b086a5e6a501d7902f9b0a94fe2852896c52b43ebb76028ba7d52c3c9701",
        "git_blob": "d6293c29da66397c8d87ab64ccdc914804acdda0",
        "created": true,
        "whole_readback_exact": true
      },
      "cause": "The final direct6 audit application places its six arguments on the same line. The check incorrectly expected the multiline layout used by the other four endpoints.",
      "correction": "Use the exact one-line separator for endpoint4 and retain the exact multiline separators for endpoints0 through3. All full argument sequences, full headers and types are unchanged.",
      "source_change": false,
      "native": 0
    }
  ],
  "source_change": false
};

function sixGraph(source,U,ok){
 const gd=U.declarations(source),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function pred(p){
  let ns=[{clock:0,word:[],low:[0],back:[0]}];
  for(const v of p){const out=[];for(const s of ns)for(let q=0;q<19;q++)for(let b=0;b<2;b++){const a=s.low.at(-1),z=s.back.at(-1);if(Math.floor((q+b)/10)===z&&(q+a)%10+(q+b)%10===v)out.push({clock:0,word:[...s.word,q],low:[...s.low,Math.floor((q+a)/10)],back:[...s.back,b]});}ns=out;}
  ns=ns.filter(s=>s.word[0]>0);let gs=[];
  if(p.length&&p[0]>0&&p[0]<=10){const q=p[0]<=9?p[0]+9:9;gs=[{clock:1,word:[q],low:[0,Math.floor(q/10)],back:[1]}];
   for(const v of p.slice(1)){const out=[];for(const s of gs)for(let q=0;q<19;q++)for(let b=0;b<2;b++){const old=s.word.at(-1),a=s.low.at(-1),z=s.back.at(-1);if(Math.floor((old+b)/10)===z&&(q+a)%10+(old+b)%10===v)out.push({clock:1,word:[...s.word,q],low:[...s.low,Math.floor((q+a)/10)],back:[...s.back,b]});}gs=out;}
   gs=gs.flatMap(s=>[0,1].filter(b=>Math.floor((s.word.at(-1)+b)/10)===s.back.at(-1)).map(b=>({...s,back:[...s.back,b]})));
  }return [...ns,...gs];
 }
 const raw=gd.rankTree.text.slice(gd.rankTree.text.indexOf(":=")+2),tokens=raw.match(/RankTree\.(?:node|empty)|\d+|[()[\],]/g);let p=0;
 function read(){if(tokens[p]==="("){p++;const t=read();if(tokens[p++]!==")")throw Error("tree delimiter");return t;}if(tokens[p]==="RankTree.empty"){p++;return null;}if(tokens[p++]!=="RankTree.node")throw Error("node");const code=+tokens[p++];if(tokens[p++]!=="[")throw Error("word");const w=[];while(tokens[p]!=="]"){if(tokens[p]!==",")w.push(+tokens[p]);p++;}p++;const rank=+tokens[p++];return{code,word:w,rank,left:read(),right:read()};}
 const tree=read(),nodes=[];function walk(t){if(t){walk(t.left);nodes.push(t);walk(t.right);}}walk(tree);
 const code=w=>w.reduce((a,d)=>19*a+d,1);
 function lookup(w){const c=code(w);let t=tree;while(t){if(c<t.code)t=t.left;else if(c>t.code)t=t.right;else return same(w,t.word)?t.rank:null;}return null;}
 ok("Tree exact six nodes",p===tokens.length&&nodes.length===6&&new Set(nodes.map(n=>JSON.stringify(n.word))).size===6);
 const rows=[];for(let n=0;n<nodes.length;n++){const t=nodes[n],paths=pred(t.word),inv=paths.map(s=>s.word),name="row_"+String(n).padStart(3,"0");
  ok("Actual tree key and lookup "+n,t.code===code(t.word)&&lookup(t.word)===t.rank);
  ok("Whole inverse strict rank closure "+n,inv.every(w=>lookup(w)!==null&&lookup(w)<t.rank),{word:t.word,rank:t.rank,complete_inverse:inv,paths});
  ok("Width6 reflected symmetry conflict "+n,t.word.length===6&&(t.word[0]!==t.word[5]||t.word[1]!==t.word[4]||t.word[2]!==t.word[3]));
  ok("Literal isolated row proof "+n,gd[name].text==="private theorem "+name+" :\n    checkRow rankTree SevenColumn.prefixPredecessors "+JSON.stringify(t.word)+" "+t.rank+" = true := by\n  decide\n");
  rows.push({word:t.word,rank:t.rank,complete_inverse:inv,paths});
 }
 const assembly=t=>t?"⟨"+assembly(t.left)+", row_"+String(nodes.indexOf(t)).padStart(3,"0")+", "+assembly(t.right)+"⟩":"True.intro";
 ok("Whole checked_rows tree assembly",gd.checked_rows.text==="private theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by\n  exact "+assembly(tree)+"\n");
 const roots=[[15,7,6,4,9,10],[15,7,6,4,9,11]],seen=new Set();
 function visit(w){const k=JSON.stringify(w);if(seen.has(k))return;seen.add(k);const r=rows.find(r=>same(r.word,w));if(!r)throw Error("Missing row");r.complete_inverse.forEach(visit);}roots.forEach(visit);
 ok("Both roots rank3 and every row reachable",roots.every(w=>lookup(w)===3)&&seen.size===6);
 ok("Five complete edges and terminal empty inverse",rows.reduce((s,r)=>s+r.complete_inverse.length,0)===5&&rows.filter(r=>r.rank===0).length===1&&rows.find(r=>r.rank===0).complete_inverse.length===0);
 const expected=[[[1,18,7,7,13,5],0,[]],[[3,16,15,15,6,12],1,[[1,18,7,7,13,5]]],[[7,13,12,11,14,4],2,[[3,16,15,15,6,12]]],[[7,13,12,11,14,5],2,[[3,16,15,15,6,12]]],[[15,7,6,4,9,10],3,[[7,13,12,11,14,4]]],[[15,7,6,4,9,11],3,[[7,13,12,11,14,5]]]];
 ok("Exact entire six-row graph",same(rows.map(r=>[r.word,r.rank,r.complete_inverse]),expected));
 ok("Actual nongrowth paths; complete growing enumeration empty",rows.flatMap(r=>r.paths).length===5&&rows.flatMap(r=>r.paths).every(s=>s.clock===0));
 return{nodes:6,edges:5,max_rank:3,roots,rows};
}

return function independentReview(I){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 function ok(id,p,detail){checks.push({id,pass:!!p,...(detail===undefined?{}:{detail})});if(!p)throw Error("Independent check: "+id);}
 function pin(id,raw,ex){const actual=U.pin(raw);ok(id,["bytes","sha256","git_blob"].every(k=>actual[k]===ex[k]),{actual,expected:ex});return actual;}
 function has(id,s,terms){ok(id,terms.every(x=>s.includes(x)),{required:terms});}
 function examples(s){const ps=Array.from(s.matchAll(/^example\b/gm),m=>m.index);return ps.map((p,n)=>X.signature(s.slice(p,ps[n+1]??s.length),"",true));}
 function quant(s){s=X.strip(s);let d=0;for(let p=0;p<s.length;p++){if("([{".includes(s[p]))d++;else if(")]}".includes(s[p]))d--;if(s[p]===","&&!d)return{head:s.slice(0,p),body:s.slice(p+1).trim()};}throw Error("Quantifier delimiter");}
 for(const [k,p] of Object.entries(EXPECTED))pin("Immutable input "+k,I[k],p);
 const P=JSON.parse(I.generic_packet),F=Object.fromEntries(P.files.map(f=>[f.path,f])),BI=JSON.parse(F["AUTHOR_INPUTS.json"].content),G=F["FirstOlderSixPrefixObstruction.lean.txt"].content,GA=F["ImportedAudit.lean.txt"].content,A=I.actual_source,AA=I.actual_audit,gd=U.declarations(G),ad=U.declarations(A),AP=JSON.parse(I.actual_packet),AR=JSON.parse(I.actual_author_report);
 for(const f of P.files)pin("Generic packet complete member "+f.path,f.content,{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob});
 for(const c of BI.contexts)pin("Exact dependency body "+c.path,c.text,c.pin);
 const RR=JSON.parse(I.rank3_review),CR=JSON.parse(I.combined_review),TR=JSON.parse(BI.contexts.find(c=>c.path==="copied/INDEPENDENT_REVIEW.json").text),GAR=JSON.parse(F["AUTHOR_REPORT.json"].content);
 ok("Generic packet full2/8,5 source-only",P.full_endpoint_count===2&&same(P.public_argument_counts,[8,5])&&P.native===0&&P.host===false&&P.provider_originals===false&&P.refs===false);
 ok("Generic target identities exact",U.pin(G).git_blob==="1926d09d35b2d1ccd5a170f3ce2cd66b898ab5f1"&&U.pin(GA).git_blob==="643bf50f6eeb73dd73aac1b01eb645c655e5deef");
 ok("Rank3 full386+26 review reused",RR.passed===386&&RR.failed===0&&RR.findings_count===26);
 ok("Combined full238+22 review reused",CR.passed===238&&CR.failed===0&&CR.findings_count===22);
 ok("Copied six transport1766+25 review reused",TR.passed===1766&&TR.failed===0&&TR.findings_count===25);
 ok("Both author reports kept distinct",GAR.passed===300&&GAR.failed===0&&GAR.findings_count===18&&AR.passed===62&&AR.failed===0&&AR.findings_count===16);
 ok("Actual final packet full3/24,24,6",AP.full_endpoint_count===3&&same(AP.public_argument_counts,[24,24,6])&&AP.files.length===8&&AP.files.every(f=>f.created&&f.whole_readback_exact));
 ok("Actual final source/audit identity",["bytes","sha256","git_blob"].every(k=>AP.source[k]===EXPECTED.actual_source[k]&&AP.audit[k]===EXPECTED.actual_audit[k]));
 ok("Actual final exact three source authorities",AP.dependencies.rank3.source===EXPECTED.rank3_source.git_blob&&AP.dependencies.rank3.review===EXPECTED.rank3_review.git_blob&&AP.dependencies.small_six.source===U.pin(G).git_blob&&AP.dependencies.small_six.packet===EXPECTED.generic_packet.git_blob&&AP.dependencies.combined.source===EXPECTED.combined_source.git_blob&&AP.dependencies.combined.review===EXPECTED.combined_review.git_blob);
 const names=["numeric_after_four_no_surviving_first_six","actual196_no_surviving_first_six","actual196_first_family_exclusion","actual196_current_six_third_only","actual196_current_six_third_only_direct"],sources=[G,G,A,A,A],sigs=names.map((n,i)=>X.signature(sources[i],n)),audits=[...examples(GA),...examples(AA)],args24=["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"],argumentsList=[["n","t","hn","ht","d","L","hd","hL"],["t","d","L","hd","hL"],args24,args24,["t","d","L","hd","hL","hCurrent"]];
 ok("Exact five public endpoint inventory",same(Object.values(gd).filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names.slice(0,2))&&same(Object.values(ad).filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names.slice(2))&&audits.length===5);
 for(let n=0;n<5;n++){ok("Complete public argument list "+n,same(U.args(sigs[n].header,names[n]),argumentsList[n]));ok("Imported audit identical domain "+n,sigs[n].binders===audits[n].binders);if(n!==2)ok("Imported audit identical full result "+n,sigs[n].result===audits[n].result);}
 const meta=JSON.parse(F["ENDPOINTS.json"].content);
 for(let n=0;n<2;n++)ok("Generic full metadata "+n,meta.endpoints[n].full_type===sigs[n].header.trimEnd()&&meta.endpoints[n].audit_full_type===audits[n].header.trimEnd()&&same(meta.endpoints[n].arguments,argumentsList[n]));
 const imports=s=>Array.from(s.matchAll(/^import (\S+)$/gm),m=>m[1]);
 ok("Generic sole accepted import",same(imports(G),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 ok("Actual exact three imports",same(imports(A),["P196.Direct196Nongrowth.ActualElevenFirstOlderRankThree","P196.Direct196Nongrowth.FirstOlderSixPrefixObstruction","P196.Direct196Nongrowth.ActualElevenCurrentSixMinimumWidth"]));
 ok("Exact current target audit imports",same(imports(GA),["P196.Direct196Nongrowth.FirstOlderSixPrefixObstruction"])&&same(imports(AA),["P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly"]));
 for(const [n,s] of [["generic",G],["actual",A],["generic audit",GA],["actual audit",AA]]){ok(n+" strict options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 4000000"));ok(n+" no source proof escape",!/^\s*(?:axiom|opaque)\b/m.test(s)&&! /\b(?:sorry|admit|sorryAx|unsafe|native_decide)\b/.test(s));}
 ok("Both actual scopes open DecimalZeroGap",A.includes("DecimalZeroGap")&&AA.includes("DecimalZeroGap"));
 const copy=BI.contexts.find(c=>c.path==="copied/OlderThirdSixPrefixHistoryCuts.lean.txt"),oldDecl=U.declarations(copy.text),copied=[];
 for(const n of ["sixWidthConflict","conflict_width_seven","numeric_six_time_le_rank"]){ok("Whole copied private declaration "+n,gd[n].text===oldDecl[n].text&&gd[n].private&&oldDecl[n].private);copied.push({name:n,current:U.pin(gd[n].text),prior:U.pin(oldDecl[n].text),whole_exact:true,private_in_both:true});}
 ok("Copied exact source authority",copy.pin.git_blob==="671d30818a30245c46fa460c99714bbbb3bd8c4c"&&P.copied_transport.peer_review==="f7438a8459922d93026814de90d217314dcb84f4");
 const math=sixGraph(G,U,ok),graph=JSON.parse(F["EXACT_GRAPH.json"].content);
 ok("Published graph independently reproduced",graph.nodes.length===6&&graph.nodes.every(r=>{const n=math.rows.find(n=>same(n.word,r.word));return n&&n.rank===r.rank&&same(n.complete_inverse,r.complete_inverse)&&same(n.paths,r.paths);})&&graph.complete===true&&graph.open_frontier.length===0);
 const foundation=BI.contexts.find(c=>c.path.includes("Foundations/Lychrel")).text,inv=BI.contexts.find(c=>c.path.includes("PrefixInverse.lean")).text,actualInv=BI.contexts.find(c=>c.path.includes("ActualPrefix.lean")).text,cert=BI.contexts.find(c=>c.path.includes("PrefixCertificate.lean")).text;
 has("Accepted full inverse nongrowth equations",inv,["(List.range 19).flatMap fun a =>","(List.range 2).flatMap fun z =>","if carry a z = y ∧ v = lowDigit a x + lowDigit a z then","(noOverflowPred p (carry a x) z).map (a :: ·)","(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"]);
 has("Accepted full inverse growth including terminal boundary",inv,["if carry prev z = y ∧ v = lowDigit a x + lowDigit prev z then","(overflowTailPred p a (carry a x) z).map (a :: ·)","| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []","def overflowFirst (v : Nat) : Nat := if v ≤ 9 then v + 9 else 9"]);
 has("Accepted full-word lookup semantics",cert,["def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1","else if w = p then some r else none","(pred p).all (checkBelow tree r)"]);
 has("Copied boundary exact reflected indices",gd.conflict_width_seven.text,["have hsix : L = 6 := by omega","have hs0 := ha.2.2.2.1 0 (by omega)","have hs1 := ha.2.2.2.1 1 (by omega)","have hs2 := ha.2.2.2.1 2 (by omega)","q 0 = q 5","q 1 = q 4","q 2 = q 3"]);
 ok("Numeric reflected6 indices",6-1===5&&6-1-1===4&&6-1-2===3);
 has("Copied six-width numeric induction interface",gd.numeric_six_time_le_rank.text,["Canonical (orbit n t) d L → 6 ≤ L →","lookup tree (wordPrefix (columnSum d L) 6) = some r →","have hL7 := conflict_width_seven","have hW6 : 6 ≤ W := by","(hrep i (by omega)).symm.trans (hcols i (by omega))"]);
 has("All six pointwise canonical transports",gd.numeric_six_time_le_rank.text,["hagree 0 (by omega), hagree 1 (by omega), hagree 2 (by omega)","hagree 3 (by omega), hagree 4 (by omega), hagree 5 (by omega)","actual_mem_prefixPredecessors q W 6 ha (by decide) (by omega)","checkedRows_closed hrows hr hmem","have htime : t ≤ s := ih e W s he (by omega) hs"]);
 has("Accepted inverse permits full6 on width6",actualInv,["theorem actual_mem_prefixPredecessors (q : Nat → Nat) (L k : Nat)","(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L)"]);
 ok("Both generic roots use same exact rank3 call",(gd.numeric_after_four_no_surviving_first_six.text.match(/rankTree checked_rows checked_widths n hn t d L 3 hd hL hLookup/g)||[]).length===2);
 has("Actual196 full5 derives age internally",gd.actual196_no_surviving_first_six.text,["DecimalWidthGrowth.numeric196_width_bounds t","(DecimalPrefixObstruction.canonical_columns_agree\n      (orbit 196 t) d e L W hd he).1","have ht : 4 ≤ t := by omega","exact numeric_after_four_no_surviving_first_six 196 t (by decide) ht d L hd hL"]);
 has("Accepted current width upper bound",foundation,["theorem numeric196_width_bounds (K : Nat)","K+11 ≤ 4*W ∧ 2*W ≤ K+7"]);
 ok("Width6 implies numeric age at least5, sufficient for4",2*6-7===5&&5>=4);

 const R=X.signature(I.rank3_source,"actual196_first_older_rank_three"),RA=X.signature(I.rank3_audit,"",true),O=X.signature(I.older_forks_source,"actual196_older_incoming_forks"),C=X.signature(I.combined_source,"actual196_current_six_width_and_older_split"),ep=X.split(sigs[2].result,"∧"),ea=X.split(audits[2].result,"∧");
 ok("Complete rank3 return remains first conjunct",X.strip(ep[0])===X.strip(R.result));
 ok("Complete expanded parent audit remains first conjunct",X.strip(ea[0])===X.strip(RA.result));
 ok("Same original24 domain for both actual endpoints",sigs[2].binders===R.binders&&sigs[3].binders===R.binders&&norm(sigs[3].binders)===norm(C.binders));
 const desiredExclusion="r = 6 → columnSum d L 5 = 14 → wordPrefix (columnSum c C) 5 = [4,11,15,10,11] → False";
 ok("Only exact guarded exclusion appended",ep[1]===ea[1]&&norm(X.strip(ep[1]))===norm(desiredExclusion));
 ok("Four first projections equal accepted original Forks",X.project(R.result,[1,1,1,1])===X.strip(O.result));
 const rj=quant(X.split(R.result,"∧")[1]),rc=X.split(rj.body,"→"),rf=X.split(rc[1],"→"),rk=quant(rf[1]),rks=X.split(rk.body,"∧"),rp=quant(rks[1]),rps=X.split(rp.body,"∧"),oj=quant(X.project(O.result,[2,2])),ojb=X.split(oj.body,"∧"),obranch=X.split(ojb[1],"∨"),other=quant(obranch[1]);
 ok("Same actual j canonical and first branch record",norm(oj.head)===norm("∃ (j : Nat → Nat) (J : Nat)")&&X.strip(ojb[0])===X.strip(rc[0])&&X.strip(obranch[0])===X.strip(rf[0]));
 ok("Original p actual canonical is exact projection",norm(X.project(rps[0],[1]))===norm("Canonical (orbit 196 (t-8)) p P"));
 ok("Original p width>=8 is exact projection",norm(X.project(rps[0],[2,2,1]))==="8≤P");
 const fixed=X.project(rps[1],[2,2,2,2,2,2]),fr1=X.split(fixed,"→"),fr2=X.split(fr1[1],"→"),rows=X.split(fr2[1],"∨");
 ok("Retained conditional six rows use unchanged r6/D5",norm(fr1[0])==="r=6"&&norm(fr2[0])==="columnSumdL5=14");
 ok("First row yields actual same P6 root10",norm(X.project(rows[0],[2,2,2]))===norm("wordPrefix (columnSum p P) 6 = [15,7,6,4,9,10]"));
 ok("Second row yields actual same P6 root11",norm(X.project(rows[1],[2,2,2]))===norm("wordPrefix (columnSum p P) 6 = [15,7,6,4,9,11]"));
 const E=ad.actual196_first_family_exclusion.text;
 has("Full24 rank3 call with no premise change",E,["ActualElevenFirstOlderRankThree.actual196_first_older_rank_three\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","refine ⟨hParent,?_⟩","intro hrSix hD5 hFirstPrefix"]);
 has("Exact old Forks extraction",E,["have hOld := hParent.1.1.1.1","obtain ⟨j,J,hj,hBranches⟩ := hOld.2.2","rcases hBranches with hFirst | hOther"]);
 has("Same p/P canonical supplied to full5 exclusion",E,["obtain ⟨k,K,_hOldK,p,P,hOldP,hFixed⟩ := hParent.2 j J hj hFirst","have hP8 : 8≤P := hOldP.2.2.1","FirstOlderSixPrefixObstruction.actual196_no_surviving_first_six\n        (t-8) p P hOldP.1 (by omega)"]);
 has("Both correlated branches contradicted explicitly",E,["have hCorrelated := hFixed.2.2.2.2.2.2 hrSix hD5","exact hCuts.1 hSix.2.2.2","exact hCuts.2 hFifteen.2.2.2"]);
 const op=X.split(X.project(other.body,[...Array(11).fill(2),1]),"∨");
 ok("Other branch tuple exact middle/third prefix split",norm(X.project(op[0],[1]))===norm("wordPrefix (columnSum c C) 5 = [4,14,2,16,6]")&&norm(X.project(op[1],[1]))===norm("wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"));
 has("Other-branch contradiction normalizes actual coefficient1",E,["obtain ⟨g,h,G,H,_hg,_hh,_hf1,_hf2,\n      _hJ6,_hG6,_hH9,_hJC,_hGJ,_hGH,_hLH,hPairs,_hRest⟩ := hOther","change columnSum c C 1=11 at hFirstOne","rcases hPairs with ⟨hMiddlePrefix,_⟩ | ⟨hThirdPrefix,_⟩"]);
 ok("Both other branches give actual coefficient14",(E.match(/change columnSum c C 1=14 at hOtherOne/g)||[]).length===2);
 const cp=X.split(C.result,"∧")[1],cg1=X.split(cp,"→"),cg2=X.split(cg1[1],"→"),choice=X.project(cg2[1],[2,1]),width=X.project(cg2[1],[2,2]);
 ok("Existing combined guards match",norm(cg1[0])==="r=6"&&norm(cg2[0])==="columnSumdL5=14");
 ok("Existing combined first/third alternatives exact",norm(choice)===norm("wordPrefix (columnSum c C) 5 = [4,11,15,10,11] ∨ wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"));
 ok("Existing third width17 implication exact",norm(width)===norm("wordPrefix (columnSum c C) 5 = [4,14,2,16,8] → 17 ≤ L"));
 has("Third-only exact inherited split application",ad.actual196_current_six_third_only.text,["ActualElevenCurrentSixMinimumWidth.actual196_current_six_width_and_older_split\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent","have hResult := hCombined.2 hrSix hD5","rcases hResult.2.1 with hFirst | hThird","exact False.elim (hExclusion.2 hrSix hD5 hFirst)","exact ⟨hThird,hResult.2.2 hThird⟩"]);
 ok("Third-only complete result exact",norm(sigs[3].result)===norm("r = 6 → columnSum d L 5 = 14 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧ 17 ≤ L"));
 const D=ad.actual196_current_six_third_only_direct.text;
 for(const [d,L,k] of [["c","C",5],["b","B",4],["f","U",3],["a","V",2],["e","W",1]])has("Actual canonical predecessor t-"+k,D,["obtain ⟨"+d+", "+L+", h"+d+"⟩ :=","canonical_exists (orbit 196 (t-"+k+")) (orbit_positive 196 (by decide) _)"]);
 ok("Exactly five direct canonical witnesses",(D.match(/canonical_exists /g)||[]).length===5);
 for(let k=0;k<6;k++)has("Explicit direct actual current coefficient "+k,D,["have h"+k+" := congrArg (fun w : Word => w["+k+"]!) hCurrent","change columnSum d L "+k+" = "+[1,7,15,11,6,14][k]+" at h"+k]);
 has("Direct exact old24 instantiation",D,["rw [h0,h1,h2,h3,h4]","have hResult := actual196_current_six_third_only\n    t c b f a e d C B U V W L 6 hc hb hf ha he hd hL\n    (by decide) (by decide) hFive rfl h5"]);
 has("Direct same c/C width extraction",D,["ActualElevenOlderIncomingForks.actual196_older_incoming_forks\n      t c b f a e d C B U V W L 6 hc hb hf ha he hd hL\n      (by decide) (by decide) hFive","obtain ⟨_hClock,_hHolder,hLC,_hClock5,_hQuad⟩ := hOlder.1.1","exact ⟨hResult.2,c,C,hc,hLC,hResult.1⟩"]);
 ok("Old Forks width projection is exact L=C+3",norm(X.project(O.result,[1,1,2,2,1]))==="L=C+3");
 ok("Direct6 has no supplied ancestor or extra clock premise",norm(sigs[4].binders)===norm("(t : Nat) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L) (hCurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,6,14])"));
 ok("Direct6 complete conclusion exact",norm(sigs[4].result)===norm("17 ≤ L ∧ ∃ (c : Nat → Nat) (C : Nat), Canonical (orbit 196 (t-5)) c C ∧ L=C+3 ∧ wordPrefix (columnSum c C) 5 = [4,14,2,16,8]"));
 for(let k=0;k<5;k++){const mod=k<2?"P196.Direct196Nongrowth.FirstOlderSixPrefixObstruction":"P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly",audit=k<2?GA:AA;has("Full literal audit application and axiom directive "+k,audit,["exact "+mod+"."+names[k]+(k===4?" ":"\n    ")+argumentsList[k].join(" "),"#print axioms "+mod+"."+names[k]]);}
 ok("Actual composition has no fresh private scalar proof",Object.values(ad).every(d=>d.kind==="theorem"&&!d.private));
 ok("Exact fixed15/full18 and actions remain unchanged",I.source_scope.native===0&&I.source_scope.host===0&&I.source_scope.original_acquisition===0&&I.source_scope.refs===0&&I.source_scope.controllers===0&&I.source_scope.fixed_native_modules===15&&I.source_scope.fixed_full_endpoints===18&&same(I.source_scope.arguments,[8,5,24,24,6]));
 ok("Final actual packet remains source-only",AP.status==="SOURCE_ONLY_UNCOMPILED"&&AP.native===false&&AP.host===false&&AP.provider_originals===0&&AP.refs===0&&AP.fixed_native_closure.unchanged===true);

 const findings=[
 {id:"reviewer_harness",finding:"Two reviewer-only formatting expectations were corrected: binder line breaks against the older combined source, and the final direct6 audit's one-line argument layout. Exact typed domains and all complete argument sequences remain checked. Both failed checker bodies are preserved; no source change."},
 {id:"scope",finding:"Independent source/API/mathematics review only. No Lean compile, official replay, imported audit execution or original admission was performed."},
 {id:"frozen_inputs",finding:"Generic packet3abc and actual metadata packet0490 are exact immutable targets. All reviewed source, audit and dependency bodies are present in the complete reproducible inputs."},
 {id:"five_endpoints",finding:"The full five public endpoints have argument counts8,5,24,24,6. Every imported example preserves its complete domain and literal result."},
 {id:"six_nodes",finding:"The actual Lean tree has exactly six nodes and five complete inverse edges. Both P6 roots have rank3; the terminal [1,18,7,7,13,5] has no predecessor."},
 {id:"complete_inverse",finding:"Both growing and nongrowing inverse relations were independently evaluated at every fixed node, including the terminal high-carry condition. All five resulting paths are nongrowing."},
 {id:"carried_paths",finding:"Every published low/back carry path was reconstructed from the exact inverse equations and agrees with the frozen graph. No full-word realization is inferred."},
 {id:"rank_lookup",finding:"Actual source tree keys, full-word lookups, isolated by-decide row texts and whole checked_rows assembly were checked exactly."},
 {id:"width_boundary",finding:"Every six-prefix row violates width6 reflection. The copied boundary helper forces width>=7, allowing a predecessor of width>=6 at each induction step."},
 {id:"copied_transport",finding:"The three actual helper declarations are byte-identical to reviewed671d, including private visibility in both sources. Its1766+25 source review is reused without rerunning the251-node parent suite."},
 {id:"generic_age",finding:"The generic positive-start theorem excludes both roots after four steps. The actual196 full5 corollary derives that age internally from width>=6 and2*width<=time+7."},
 {id:"rank3_reused",finding:"The complete386+26 rank3 parent review is reused. Its full24 typed domain and entire return remain unchanged in the first actual endpoint."},
 {id:"actual_same_P",finding:"The first-family contradiction uses the SAME p/P canonical witness at t-8 and its existing P>=8 field; no new ancestor, prefix or age premise is introduced."},
 {id:"both_branches",finding:"Both F5 alternatives survive until their respective P6 equality meets the matching exclusion. The proof explicitly handles both roots."},
 {id:"fork_projection",finding:"hParent.1.1.1.1 equals the complete accepted d067 OlderForks result. Its .2.2 canonical j branch and all tuple projections were structurally checked."},
 {id:"other_branches",finding:"The other OlderForks alternatives both have c-column1=14, contradicting the supplied first-family prefix value11. Explicit change statements normalize the actual index."},
 {id:"guard_preserved",finding:"The new exclusion is conclusion-side under r=6 andD5=14. The original24 caller domain receives no additional assumption."},
 {id:"combined_reused",finding:"The existing238+22 combined source result supplies the first-or-third split and the third-family width17 implication. Its proof suite is reused, not reexecuted."},
 {id:"third_only",finding:"Eliminating the first alternative leaves exactly columnSum(c,C) prefix[4,14,2,16,8] with L>=17 under the original guards."},
 {id:"direct_canonical",finding:"The direct6 endpoint constructs five canonical rows at t-5 through t-1 internally, then passes the exact current six-prefix components into the unchanged24 interface."},
 {id:"direct_width",finding:"The direct endpoint returns the SAME constructed c/C at t-5. The exact older width projection yields L=C+3; no witness reselection occurs."},
 {id:"audit_parent",finding:"The exclusion audit preserves the entire expanded rank3 audit, then appends only the literal guarded contradiction. The other four imported results are text-exact to their complete source signatures."},
 {id:"source_status",finding:"Current source review does not promote any source-only dependency or imported object to native-accepted status. The global P196 verdict is unchanged."},
 {id:"author_separation",finding:"Generic author300+18 and actual author62+16 are retained as separate source-construction evidence. This independent checker does not rerun those author programs or old accepted suites."},
 {id:"recovery",finding:"A Functions runtime replacement interrupted an uncommitted checker save. Recovery used exact immutable blobs; the complete input transfer was saved before final checker execution. No target file was mutated."},
 {id:"fixed_scope",finding:"Host/native/provider-original/controller/ref actions are zero. The independently frozen15-module/full18 native batch remains unchanged."}
 ];
 return{
 schema:"p196-first-family-exclusion-third-only-independent-review-v1",
 status:"PASS_SOURCE_API_MATHEMATICS_ONLY",
 reviewer:"verification_route",
 generic_packet:EXPECTED.generic_packet,actual_packet:EXPECTED.actual_packet,
 sources:{generic:U.pin(G),actual:EXPECTED.actual_source},audits:{generic:U.pin(GA),actual:EXPECTED.actual_audit},
 full_endpoint_count:5,public_argument_counts:[8,5,24,24,6],
 full_endpoint_table:names.map((name,n)=>({module:n<2?"P196.Direct196Nongrowth.FirstOlderSixPrefixObstruction":"P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly",name,arguments:argumentsList[n],complete_public_header:sigs[n].header,complete_literal_audit_header:audits[n].header,status:"SOURCE_ONLY_UNCOMPILED"})),
 finite_certificate:math,copied_helpers:copied,
 retained_authorities:{rank3:{source:EXPECTED.rank3_source,audit:EXPECTED.rank3_audit,review:EXPECTED.rank3_review,passed:386,findings:26,reexecuted:false},combined:{source:EXPECTED.combined_source,audit:EXPECTED.combined_audit,review:EXPECTED.combined_review,passed:238,findings:22,reexecuted:false},transport:{source:copy.pin,review:U.pin(BI.contexts.find(c=>c.path==="copied/INDEPENDENT_REVIEW.json").text),passed:1766,findings:25,reexecuted:false},older_forks:EXPECTED.older_forks_source},
 exact_projections:{old_forks:X.project(R.result,[1,1,1,1]),same_p_canonical:X.project(rps[0],[1]),same_p_width:X.project(rps[0],[2,2,1]),same_p_six_rows:fixed,other_prefixes:X.project(other.body,[...Array(11).fill(2),1]),combined_split:choice,combined_third_width:width,direct_old_width:X.project(O.result,[1,1,2,2,1])},
 checks,passed:checks.length,failed:0,findings_count:findings.length,findings,
 author_evidence:{generic_report:U.pin(F["AUTHOR_REPORT.json"].content),generic_passed:300,generic_findings:18,actual_report:EXPECTED.actual_author_report,actual_passed:62,actual_findings:16,reexecuted:false},
 recovery_history:I.review_history,reviewer_harness_history:HARNESS_HISTORY,
 scope:{native:0,host:0,provider_originals:0,controllers:0,refs:0,accepted_suite_reexecution:0,fixed_native_modules:15,fixed_full_endpoints:18,source_correction:false},
 qualification:["This report is not a native compilation, kernel or final admission claim.","The finite inverse certifies necessary fixed prefix conditions; no broader finite-model enumeration was performed.","All supporting source bodies used by the checker are included. Actual packet author-only auxiliary members are referenced by their recorded immutable pins, not represented as independently executed."]
 };
};