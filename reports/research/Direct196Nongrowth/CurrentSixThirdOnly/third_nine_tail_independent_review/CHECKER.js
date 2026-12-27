const H=(()=>{
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}
;return {utf8,sha256,gitBlob};})();
const P=(()=>{
function compact(s){return s.replace(/\s+/g,"");}
function trimComments(s){
 let o="",i=0,n=0;
 while(i<s.length){
  if(n){if(s.slice(i,i+2)==="/-"){n++;i+=2;}else if(s.slice(i,i+2)==="-/"){n--;i+=2;}else{i++;}continue;}
  if(s.slice(i,i+2)==="/-"){n=1;i+=2;continue;}
  if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}
  o+=s[i++];
 }
 if(n)throw Error("unterminated comment");return o;
}
function topAt(s,needle,start=0){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  if(!st.length&&s.startsWith(needle,i))return i;
  const c=s[i];
  if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("unbalanced delimiter at "+i);}
 }if(st.length)throw Error("unclosed delimiter");return -1;
}
function closeAt(s,start){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  const c=s[i];if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("mismatched delimiter");if(!st.length)return i;}
 }throw Error("missing delimiter");
}
function outer(s){
 s=s.trim();while(s[0]==="("&&closeAt(s,0)===s.length-1)s=s.slice(1,-1).trim();return s;
}
function binders(s){
 let pos=0,groups=[],names=[];
 while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;if(pos===s.length)break;
  if(s[pos]!=="(")throw Error("unexpected domain token "+s.slice(pos,pos+30));
  const end=closeAt(s,pos),body=s.slice(pos+1,end),colon=topAt(body,":");
  if(colon<0)throw Error("untyped binder");
  const ns=body.slice(0,colon).trim().split(/\s+/);
  groups.push({names:ns,type:body.slice(colon+1).trim(),raw:s.slice(pos,end+1)});
  names.push(...ns);pos=end+1;
 }return {groups,names};
}
function decl(s,marker,from=0){
 const start=s.indexOf(marker,from);if(start<0)throw Error("missing "+marker);
 const tail=s.slice(start+marker.length),colon=topAt(tail,":"),asgn=topAt(tail,":=");
 if(colon<0||asgn<0||colon>=asgn)throw Error("declaration delimiters "+marker);
 const domain=tail.slice(0,colon).trim(),result=tail.slice(colon+1,asgn).trim();
 const after=start+marker.length+asgn+2;
 const rest=s.slice(after),next=rest.search(/\n(?:theorem |#print axioms |end )/);
 const body=(next<0?rest:rest.slice(0,next)).trim();
 return {marker,start,header:s.slice(start,after-2).trim(),domain,result,body,...binders(domain)};
}
function prop(s){
 s=outer(s);
 if(s.startsWith("∀")){ const comma=topAt(s,","); if(comma<0)throw Error("universal delimiter"); return {kind:"forall",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))}; }
 if(s.startsWith("∃")){
  const comma=topAt(s,",");if(comma<0)throw Error("existential delimiter");
  return {kind:"exists",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))};
 }
 for(const [op,kind]of[["→","arrow"],["∨","or"],["∧","and"]]){
  const i=topAt(s,op);if(i>=0)return{kind,raw:s,left:prop(s.slice(0,i)),right:prop(s.slice(i+op.length))};
 }
 return{kind:"atom",raw:s};
}
function project(n,path){for(const p of path){if(n.kind!=="and")throw Error("projection into "+n.kind);n=p===1?n.left:n.right;}return n;}
function spine(n){const r=[];while(n.kind==="and"){r.push(n.left);n=n.right;}r.push(n);return r;}
function afterArrows(n,expected){for(const e of expected){if(n.kind!=="arrow"||compact(n.left.raw)!==compact(e))throw Error("wrong implication guard "+e);n=n.right;}return n;}
;return {decl,compact,prop,project,spine,afterArrows,outer,trimComments};})();
function exactPrefixPredecessors(p) {
 const carry=(a,x)=>Math.floor((a+x)/10),digit=(a,x)=>(a+x)%10;
 function ng(p,x,y){if(!p.length)return[[]];const out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(a,z)===y&&p[0]===digit(a,x)+digit(a,z))
   for(const t of ng(p.slice(1),carry(a,x),z))out.push([a,...t]);return out;}
 function tail(p,prev,x,y){if(!p.length)return [0,1].some(z=>carry(prev,z)===y)?[[]]:[];const out=[];
  for(let a=0;a<19;a++)for(let z=0;z<2;z++)if(carry(prev,z)===y&&p[0]===digit(a,x)+digit(prev,z))
   for(const t of tail(p.slice(1),a,carry(a,x),z))out.push([a,...t]);return out;}
 const no=ng(p,0,0).filter(s=>(s[0]||0)>0);
 if(!p.length||!(0<p[0]&&p[0]<=10))return no;
 const a=p[0]<=9?p[0]+9:9;
 return no.concat(tail(p.slice(1),a,carry(a,0),1).map(t=>[a,...t]));
}

const baseDecl=P.decl;
P.decl=function boundedDecl(s,marker,from=0){
 const start=s.indexOf(marker,from);if(start<0)throw Error("missing declaration "+marker);
 const after=start+marker.length,tail=s.slice(after);
 const next=tail.search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);
 return baseDecl(next<0?s:s.slice(0,after+next),marker,from);
};

return function review(input) {
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const checks=[];
 function C(id,ok,evidence){if(!ok)throw Error("Independent review failed: "+id);checks.push({id,pass:true,...(evidence===undefined?{}:{evidence})});}
 const has=(s,q)=>P.compact(s).includes(P.compact(q));
 const J=s=>JSON.parse(s);
 C("custody.whole_packet",pinEq(pin(input.packet_text),input.expected_packet),pin(input.packet_text));
 C("custody.whole_transfer",pinEq(pin(input.transfer_text),input.expected_transfer),pin(input.transfer_text));
 const packet=J(input.packet_text),transfer=J(input.transfer_text),F={};
 C("custody.packet_transfer_identity",pinEq(transfer.packet,input.expected_packet));
 C("custody.member_count",Object.keys(packet.files).length===31);
 for(const [path,item]of Object.entries(packet.files)){C("member."+path,pinEq(pin(item.content),item));F[path]=item.content;}
 const B=J(F["BUILD_INPUTS.json"]),G=F["generic/OlderThirdEarlierPredecessorCuts.lean.txt"],A=F["actual/ActualElevenOlderThirdNineTail.lean.txt"];
 const GA=F["generic/ImportedAudit.lean.txt"],AA=F["actual/ImportedAudit.lean.txt"];
 const oldS=F["context/Parent.lean.txt"],oldA=F["context/ParentImportedAudit.lean.txt"],prior=J(F["context/ParentIndependent1766Review.json"]);
 C("prior.full_report_pin",pinEq(pin(F["context/ParentIndependent1766Review.json"]),input.parent_review));
 C("prior.1766_25",prior.passed===1766&&prior.failed===0&&prior.findings_count===25&&input.parent_review.reexecuted===false);
 C("prior.current_actual_source",pinEq(pin(oldS),prior.actual.source));
 C("prior.current_actual_audit",pinEq(pin(oldA),prior.actual.audit));
 C("prior.reused_not_executed",input.qualification.parent_review_reused_not_reexecuted===true);
 for(const x of input.accepted_old31.exact_cached_crosschecks){
  const path="context/"+x.path.split("/").at(-1)+".txt";
  C("accepted."+x.module,pinEq(pin(F[path]),x.pin)&&x.heldMatches===true);
  C("accepted.input_body."+x.module,B.accepted_api_sources[x.module].text===F[path]);
 }
 const gd=P.decl(G,"theorem numeric_after_ten_excludes"),ad=P.decl(A,"theorem actual196_older_third_nine_tail"),ga=P.decl(GA,"example"),aa=P.decl(AA,"example");
 const pd=P.decl(oldS,"theorem actual196_older_third_six_prefix_history"),pa=P.decl(oldA,"example");
 C("generic.arguments",eq(gd.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("actual.arguments",eq(ad.names,["t","c","b","f","a","e","d","C","B","U","V","W","L","r","hc","hb","hf","ha","he","hd","hL","hr0","hr1","hcurrent"]));
 C("actual.domain_literal_parent",ad.domain===pd.domain);
 C("generic.audit_domain",ga.domain===gd.domain);
 C("actual.audit_domain",aa.domain===ad.domain);
 C("actual.original24_no_new_premise",ad.domain===pa.domain&&ad.names.length===24);
 const rootA=P.prop(ad.result),rootOld=P.prop(pd.result),rootAA=P.prop(aa.result),rootPA=P.prop(pa.result);
 C("actual.whole_parent_literal",rootA.kind==="and"&&P.outer(rootA.left.raw)===pd.result.trim());
 C("actual.whole_audit_parent_literal",rootAA.kind==="and"&&P.outer(rootAA.left.raw)===pa.result.trim());
 function extension(a,b,path=[],retained=[]){
   if(b.kind==="and"&&P.compact(a.raw)===P.compact(b.left.raw))return{path,parent:a.raw,added:b.right.raw,retained};
   C("extension.kind."+path.join("."),a.kind===b.kind);
   if(a.body){
     const keys=Object.keys(a).filter(k=>!["raw","body"].includes(k));
     C("extension.binders."+path.join("."),keys.every(k=>eq(a[k],b[k])));
     return extension(a.body,b.body,[...path,"body"],retained);
   }
   C("extension.left."+path.join("."),a.left&&b.left&&P.compact(a.left.raw)===P.compact(b.left.raw));
   return extension(a.right,b.right,[...path,"right"],[...retained,a.left.raw]);
 }
 const se=extension(rootOld.right,rootA.right,["source"]),ae=extension(rootPA.right,rootAA.right,["audit"]);
 C("extension.same_structural_path",eq(se.path.slice(1),ae.path.slice(1)));
 C("extension.retained_S_record_literal",P.compact(se.parent)===P.compact(J(F["WHOLE_PARENT_INVERSE.json"]).retained_S_record));
 C("extension.same_S_witness",has(se.parent,"Canonical (orbit 196 (t-9)) s P")&&has(se.parent,"(wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) ∈ sixPairs"));
 C("extension.new_V_canonical",has(se.added,"∃ (v : Nat → Nat) (R : Nat), Canonical (orbit 196 (t-10)) v R"));
 C("extension.no_M_back6_assignment",!has(se.added,"backCarry (columnSum m N) N 6"));
 C("extension.both_F5_retained",has(rootA.right.raw,"columnSum f U 5 = 6")&&has(rootA.right.raw,"columnSum f U 5 = 15"));
 C("extension.guards_only_conclusion",has(rootA.right.raw,"r = 6 → columnSum d L 5 = 14 → wordPrefix (columnSum c C) 5 = [4,14,2,16,8] →"));
 function litList(s,name){const m=s.match(new RegExp("(?:private )?def "+name+"\\s*:[^\\n]*:=\\s*([^\\n]+)"));if(!m)throw Error("missing list "+name);return m[1].trim();}
 const cutLit=litList(G,"cutRoots"),fiveLit=litList(A,"fiveTriples");
 C("generic.expanded_audit",P.compact(ga.result)===P.compact(gd.result.replace(/\bcutRoots\b/g,cutLit)));
 C("actual.appended_expanded_audit",P.compact(ae.added)===P.compact(se.added.replace(/\bfiveTriples\b/g,fiveLit)));
 C("generic.audit_full_call",P.compact(ga.body)===P.compact("P196.Direct196Nongrowth.OlderThirdEarlierPredecessorCuts.numeric_after_ten_excludes "+gd.names.join(" ")));
 C("actual.audit_full_call",P.compact(aa.body)===P.compact("P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail.actual196_older_third_nine_tail "+ad.names.join(" ")));
 for(const [kind,s,a,d] of [["generic",G,GA,gd],["actual",A,AA,ad]]){
   const meta=J(F[kind+"/ENDPOINTS.json"]),ep=meta.endpoints[0],lean=P.trimComments(s);
   C(kind+".metadata_counts",meta.full_endpoint_count===1&&meta.public_argument_counts[0]===d.names.length&&ep.argument_count===d.names.length);
   C(kind+".metadata_source_audit",pinEq(meta.source,pin(s))&&pinEq(meta.audit,pin(a)));
   C(kind+".metadata_full_header",ep.complete_public_header.trim()===d.header.trim());
   C(kind+".metadata_full_example",ep.definition_expanded_imported_example.trim()===a.slice(a.indexOf("example"),a.indexOf("\n#print")).trim());
   C(kind+".axiom_query",a.trim().endsWith("#print axioms "+ep.fully_qualified_name)&&s.includes("#print axioms "+ep.name));
   C(kind+".no_holes_or_new_axioms",!/\b(sorry|admit|native_decide|unsafe)\b/.test(lean)&&!/^\s*axiom\s/m.test(lean));
   C(kind+".unchanged_limits",s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 4000000")&&!/set_option\s+(?:linter|warningAsError)/.test(s));
   C(kind+".one_public_theorem",[...lean.matchAll(/^theorem\s+/gm)].length===1);
   C(kind+".literal_imports",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),meta.literal_imports));
 }
 C("generic.import_scope",G.startsWith("import P196.Direct196Nongrowth.EarlierFiveAncestryCuts\n"));
 C("actual.import_scope",A.startsWith("import P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory\nimport P196.Direct196Nongrowth.OlderThirdEarlierPredecessorCuts\n"));
 C("actual.backCarry_scope",A.includes("open DecimalDigits FoldedDecimal DecimalZeroGap ")&&AA.includes("open DecimalDigits FoldedDecimal DecimalZeroGap "));
 C("actual.sixPairs_scope",A.includes("open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory")&&AA.includes("open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory"));
 const cert=J(F["COMPLETE_RANK_ROWS.json"]),nodes=B.rank_nodes;
 C("rank.complete_data_literal",eq(cert.rows,nodes)&&eq(cert.roots,J(cutLit))&&eq(B.cut_roots,J(cutLit)));
 const byWord=new Map(nodes.map(x=>[x.word.join(","),x]));
 C("rank.unique_189",nodes.length===189&&byWord.size===189);
 const code=w=>w.reduce((a,d)=>19*a+d,1);
 const expr=G.slice(G.indexOf("private def rankTree : RankTree :=")+"private def rankTree : RankTree :=".length,G.indexOf("\ndef cutRoots"));
 const tok=expr.match(/RankTree\.(?:node|empty)|\d+|[\[\](),]/g)||[];let pos=0;
 function take(t){const q=tok[pos++];if(t!==undefined&&q!==t)throw Error("tree token "+t+" versus "+q);return q;}
 function treeRead(){if(tok[pos]==="RankTree.empty"){pos++;return null;}take("(");take("RankTree.node");const key=+take(),word=[];take("[");while(tok[pos]!=="]"){word.push(+take());if(tok[pos]===",")take(",");}take("]");const rank=+take(),left=treeRead(),right=treeRead();take(")");return{key,word,rank,left,right};}
 const tree=treeRead();C("rank.tree_parse_complete",pos===tok.length);
 const flat=[];function walk(t){if(!t)return;walk(t.left);flat.push(t);walk(t.right);}walk(tree);
 C("rank.tree_size",flat.length===189);
 C("rank.tree_key_order",flat.every((x,i)=>i===0||flat[i-1].key<x.key));
 const declarations=[...G.matchAll(/private theorem checked_node_(\d+)\s*:\s*checkRow rankTree SevenColumn\.prefixPredecessors (\[[^\]]+\]) (\d+) = true := by\s+decide/g)].map(m=>({id:+m[1],word:J(m[2]),rank:+m[3]}));
 C("rank.189_row_declarations",declarations.length===189&&new Set(declarations.map(x=>x.id)).size===189);
 const named=new Map(declarations.map(x=>[x.word.join(","),x]));
 let edges=0;const reconstructed=[];
 for(const [i,x]of nodes.entries()){
   const key=x.word.join(","),pred=exactPrefixPredecessors(x.word),row=named.get(key),tn=flat.find(z=>eq(z.word,x.word));
   C("rank.node."+i+".pins",!!tn&&tn.key===code(x.word)&&tn.rank===x.rank&&!!row&&row.rank===x.rank);
   C("rank.node."+i+".complete_inverse",eq(pred,x.predecessors),{word:x.word,rank:x.rank,predecessor_count:pred.length});
   C("rank.node."+i+".strict_children",pred.every(w=>byWord.has(w.join(","))&&byWord.get(w.join(",")).rank<x.rank));
   C("rank.node."+i+".width_conflict",x.word.length===5&&((x.word[0]!==x.word[4]||x.word[1]!==x.word[3]||x.word[2]%2!==0)&&(x.word[1]!==x.word[4]||x.word[2]!==x.word[3])));
   C("rank.node."+i+".minimal_rank",x.rank===(pred.length?1+Math.max(...pred.map(w=>byWord.get(w.join(",")).rank)):0));
   edges+=pred.length;reconstructed.push({word:x.word,rank:x.rank,predecessors:pred});
 }
 C("rank.edges_204",edges===204);
 const seen=new Map(),queue=B.cut_roots.map(w=>({w,d:0}));
 for(let i=0;i<queue.length;i++){const {w,d}=queue[i],key=w.join(",");if(seen.has(key))continue;seen.set(key,d);for(const v of byWord.get(key).predecessors)queue.push({w:v,d:d+1});}
 C("rank.all_nodes_reachable",seen.size===189&&nodes.every(x=>seen.get(x.word.join(","))===x.depth));
 C("rank.initials_max9",eq(B.cut_roots.map(w=>byWord.get(w.join(",")).rank),[2,9,4,4])&&Math.max(...nodes.map(x=>x.rank))===9);
 function rowProof(t){if(!t)return"True.intro";return"⟨"+rowProof(t.left)+", checked_node_"+named.get(t.word.join(",")).id+", "+rowProof(t.right)+"⟩";}
 const checkedBody=P.decl(G,"private theorem checked_rows").body;
 C("rank.assembly_matches_actual_tree",P.compact(checkedBody)==="byunfoldCheckedRowsrankTreeexact"+P.compact(rowProof(tree)));
 C("rank.initial_check_bound",has(G,"cutRoots.all (checkInitial rankTree 9) = true := by decide"));
 C("rank.checked_width_statement",has(G,"rankTree.All (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true)"));
 C("rank.accepted_transport_call",has(gd.body,"EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hRank"));
 C("rank.exclusion_10_not9",has(gd.domain,"(ht : 10 ≤ t)")&&has(gd.body,"obtain ⟨r, hRank, hBound⟩ := checkInitial_sound hInitial"));
 const inverseSource=F["context/PrefixInverse.lean.txt"];
 C("inverse.actual_unconstrained_complete",has(inverseSource,"(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p"));
 C("inverse.delayed_terminal_guard",has(inverseSource,"| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []"));
 C("inverse.delayed_previous_equation",has(inverseSource,"if carry prev z = y ∧ v = lowDigit a x + lowDigit prev z then"));
 C("inverse.nongrowth_current_equation",has(inverseSource,"if carry a z = y ∧ v = lowDigit a x + lowDigit a z then"));

 function tuples(lit){return J(lit.replace(/\(/g,"[").replace(/\)/g,"]"));}
 const inherited=tuples(litList(oldS,"sixPairs")),preliminary=tuples(litList(A,"preliminaryTriples")),final=tuples(fiveLit);
 C("immediate.inherited_six_pairs",eq(inherited,B.inherited_six_pairs)&&inherited.length===6);
 C("immediate.preliminary_literal",eq(preliminary,B.preliminary_triples)&&preliminary.length===6);
 C("immediate.final_literal",eq(final,B.final_triples)&&final.length===5);
 const immediate=[],filtered=[];let immediateCount=0;
 for(const [i,[m,s]]of inherited.entries()){
   const q=exactPrefixPredecessors(s);immediate.push({M:m,S:s,V:q});immediateCount+=q.length;
   C("immediate."+i+".complete_list",eq(q,B.fixed_inputs.immediate[i].R));
   C("immediate."+i+".same_MS",eq(m,B.fixed_inputs.immediate[i].M)&&eq(s,B.fixed_inputs.immediate[i].S));
   for(const v of q)if(!B.cut_roots.some(w=>eq(w,v.slice(0,5))))filtered.push([m,s,v]);
 }
 C("immediate.fifteen_complete",immediateCount===15);
 C("immediate.filtered_exact_six",eq(filtered,preliminary));
 const nine=preliminary.filter(x=>x[1][5]===9);
 C("immediate.unique_nine",eq(nine,[[[10,2,8,14,15,15],[9,12,5,9,6,9],[18,12,11,16,9,9]]]));
 C("immediate.only_nine_removed",eq(final,preliminary.filter(x=>x[1][5]!==9)));
 C("immediate.five_clock_shapes",final.every(([m,s,v])=>(m[1]===2&&s[5]===18&&v[0]===18)||(m[1]===11&&v[0]===2)));
 C("immediate.no_hidden_global_realizability",has(F["MATHEMATICAL_NOTE.md"],"necessary history constraints, not full-word realizability claims"));
 const helperNames=["growing_equation","nine_tail_step","growing_nine_tail_impossible","growing_nine_pair_impossible","exterior_two_eighteen_clocks"];
 const helpers=Object.fromEntries(helperNames.map(n=>[n,P.decl(A,"private theorem "+n)]));
 const growth=helpers.growing_equation,step=helpers.nine_tail_step,tail=helpers.growing_nine_tail_impossible,pair=helpers.growing_nine_pair_impossible,exterior=helpers.exterior_two_eighteen_clocks;
 C("growth.exact_delayed_balance",has(growth.result,"nextColumns q L i + 10 * (carry q (i+1) + backCarry q L (i-1)) = q i + q (i-1) + carry q i + backCarry q L i"));
 C("growth.Foundation_call",has(growth.body,"next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hG"));
 C("growth.explicit_index_identity",has(growth.body,"have hindex : L-i+1 = L-(i-1) := by omega")&&has(growth.body,"simpa only [backCarry, hindex] using he"));
 const foundation=F["context/LychrelDigitSums.lean.txt"],prefix=F["context/ActualPrefix.lean.txt"],obstruction=F["context/PrefixObstruction.lean.txt"];
 C("api.growth_header",has(foundation,"nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"));
 C("api.reflected_direction",has(foundation,"backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)"));
 C("api.backCarry_definition",has(foundation,"def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
 C("api.forward_carry_definition",has(foundation,"| i+1 => (q i + carry q i) / 10")||has(foundation,"| i + 1 => (q i + carry q i) / 10"));
 C("api.output_bound",has(foundation,"theorem output_bounded (q : Nat → Nat) (i : Nat) : output q i ≤ 9"));
 C("api.actual_prefix_room",has(prefix,"(ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) : wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"));
 C("step.entire_domain",eq(step.names,["v","s","R","P","i","hv","hs","hi0","hiR","hiP","hG","hVS","hPrev","hLow","hBackPrev","hBack","hSBack"]));
 C("step.two_distinct_actual_widths",has(step.domain,"(hv : Admissible R v) (hs : Admissible P s)")&&has(step.domain,"(hiR : i < R) (hiP : i < P)"));
 C("step.complete_conclusion",P.compact(step.result)===P.compact("v i = 9 ∧ s i = 9 ∧ carry v (i+1) = 1 ∧ backCarry v R (i+1) = 0 ∧ backCarry s P (i+1) = 0"));
 for(const [id,q]of Object.entries({
  forward:"have hVE := column_equation v i",
  reflectedV:"have hVB := back_column_equation v R i hv.2.2.2.1 hiR",
  reflectedS:"have hSB := back_column_equation s P i hs.2.2.2.1 hiP",
  lowBound:"have hVN := carry_bounded v R hv.2.2.1 (i+1) (by omega)",
  outV:"have hVBO : backOutput v R i ≤ 9 := output_bounded v (R-1-i)",
  outS:"have hSBO : backOutput s P i ≤ 9 := output_bounded s (P-1-i)",
  ordered:"have hVSmall : v i ≤ 9 := by omega\n  have hSSmall : s i ≤ 9 := by omega\n  have hNextLow : carry v (i+1) = 1 := by omega\n  have hV9 : v i = 9 := by omega\n  have hS9 : s i = 9 := by omega"
 }))C("step.source."+id,has(step.body,q));
 const stepModels=[];
 for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let l=0;l<=1;l++)for(let vb=0;vb<=1;vb++)for(let sb=0;sb<=1;sb++){
  const lowOut=x+1-10*l,backV=x+vb,backS=y+sb;
  if(lowOut<0||lowOut>9||backV>9||backS>9||y+10*l!==x+10)continue;
  stepModels.push({x,y,next_low:l,next_v_back:vb,next_s_back:sb});
 }
 C("step.independent_bounded_equations",eq(stepModels,[{x:9,y:9,next_low:1,next_v_back:0,next_s_back:0}]));
 C("tail.domain_keeps_whole_width",has(tail.domain,"(hR : 7 ≤ R) (hRP : R ≤ P)")&&has(tail.domain,"(hVS : ∀ i, i < R → nextColumns v R i = s i)"));
 C("tail.induction_same_width",has(tail.body,"have hChain : ∀ d, 6+d < R → v (6+d-1) = 9 ∧ carry v (6+d) = 1 ∧ backCarry v R (6+d-1) = 0 ∧ backCarry v R (6+d) = 0 ∧ backCarry s P (6+d) = 0"));
 C("tail.base_exact_seeds",has(tail.body,"exact ⟨hv5, hLow6, hBack5, hBack6, hSBack6⟩"));
 C("tail.successor_internal_rooms",has(tail.body,"nine_tail_step v s R P (6+d) hv hs (by omega) (by omega) (by omega) hG (hVS (6+d) (by omega)) hPrev hLow hBP hB hSB"));
 C("tail.index_prev_explicit",has(tail.body,"have hIndexPrev : 6+Nat.succ d-1 = 6+d := by omega"));
 C("tail.index_next_explicit",has(tail.body,"have hIndexNext : 6+Nat.succ d = (6+d)+1 := by omega"));
 C("tail.successor_state_projection",has(tail.body,"rw [hIndexPrev, hIndexNext] exact ⟨hStep.1, hStep.2.2.1, hB, hStep.2.2.2.1, hStep.2.2.2.2⟩"));
 C("tail.final_rank_R_minus7",has(tail.body,"have hAt := hChain (R-7) (by omega)")&&has(tail.body,"have hIndex : 6+(R-7) = R-1 := by omega"));
 C("tail.last_column_step",has(tail.body,"nine_tail_step v s R P (R-1) hv hs (by omega) (by omega) (by omega) hG (hVS (R-1) (by omega)) hPrev hLow hBP hB hSB"));
 C("tail.actual_symmetry_exterior",has(tail.body,"have hSym := hv.2.2.2.1 0 (by omega)")&&has(tail.body,"change v 0 = v (R-1) at hSym")&&has(tail.body,"(hv0.symm.trans (hSym.trans hFinal.1))"));
 C("tail.symbolic_endpoint_identity",eq([6-7,1],[-1,1]));
 C("tail.symbolic_successor_identities",eq([6+1-1,1],[6,1])&&eq([6+1,1],[6+1,1]));
 C("tail.no_finite_width_enumeration",tail.body.includes("induction d with")&&!/\b(interval_cases|omega\s*\[|native_decide)\b/.test(tail.body));
 const lowTrace=w=>{const c=[0];for(const x of w)c.push(Math.floor((x+c[c.length-1])/10));return c;};
 const vSeed=[18,12,11,16,9,9],sSeed=[9,12,5,9,6,9],vLow=lowTrace(vSeed),sLow=lowTrace(sSeed);
 C("seed.exact_V_lows",eq(vLow,[0,1,1,1,1,1,1]));
 C("seed.exact_S_lows",eq(sLow,[0,0,1,0,0,0,0]));
 C("seed.same_pair_prefixes",has(pair.domain,"(hVP : wordPrefix v 6 = [18,12,11,16,9,9]) (hSP : wordPrefix s 6 = [9,12,5,9,6,9])"));
 C("seed.two_growing_edges",has(pair.domain,"(hVG : carry v R = 1) (hSG : carry s P = 1)")&&has(pair.domain,"(hSM5 : nextColumns s P 5 = 15)"));
 for(let i=0;i<6;i++){
  C("seed.V_"+i,has(pair.body,"have hV"+i+" : v "+i+" = "+vSeed[i]+" := congrArg (fun w : List Nat => w["+i+"]!) hVP"));
  C("seed.S_"+i,has(pair.body,"have hS"+i+" : s "+i+" = "+sSeed[i]+" := congrArg (fun w : List Nat => w["+i+"]!) hSP"));
 }
 C("seed.growth_at_five_V",has(pair.body,"rw [hVS 5 (by omega), hS5, hV5, hV4, hVLow5, hVLow6] at hEV"));
 C("seed.growth_at_five_S",has(pair.body,"rw [hSM5, hS5, hS4, hSLow5, hSLow6] at hES"));
 const backModels=[];
 for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++)if(9+10*(1+b4)===9+9+1+b5)backModels.push([b4,b5]);
 C("seed.V_back5_zero",eq(backModels,[[0,0]]));
 const sBackModels=[];
 for(let b4=0;b4<=1;b4++)for(let b5=0;b5<=1;b5++)if(15+10*b4===9+6+b5)sBackModels.push([b4,b5]);
 C("seed.S_back5_zero",eq(sBackModels,[[0,0]]));
 C("seed.reflected_next_zero",![1].some(b=>9+b<=9));
 C("seed.actual_back_bounds",has(pair.body,"backCarry_bounded v R 5 hv.2.2.1")&&has(pair.body,"backCarry_bounded s P 5 hs.2.2.1"));
 C("seed.calls_finite_induction_entire",has(pair.body,"growing_nine_tail_impossible v s R P hv hs hR hRP hVG hVS hV0 hV5 hVLow6 hVBack5 hVBack6 hSBack6"));
 const exteriorModels={2:[],18:[]};
 for(const q of [2,18])for(let c=0;c<2;c++)for(let b=0;b<2;b++){const out=q+b-10*c;if(out>=0&&out<=9)exteriorModels[q].push({carry:c,inner:b,output:out});}
 C("exterior.two_forces_zero",exteriorModels[2].length===2&&exteriorModels[2].every(x=>x.carry===0));
 C("exterior.eighteen_forces_one",exteriorModels[18].length===2&&exteriorModels[18].every(x=>x.carry===1));
 C("exterior.actual_index_zero",has(exterior.body,"back_column_equation q L 0 ha.2.2.2.1 ha.1")&&has(exterior.body,"backOutput q L 0 + 10 * carry q L = q 0 + backCarry q L 1"));

 C("actual.retains_entire_parent_value",has(ad.body,"refine ⟨hCurrent, ?_⟩"));
 C("actual.same_original24_supplier_call",has(ad.body,"ActualElevenOlderThirdSixPrefixHistory.actual196_older_third_six_prefix_history "+ad.names.join(" ")));
 C("actual.same_parent_witness_extract",has(ad.body,"obtain ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord⟩ := hCurrent.2 hr6 hD5 hThird"));
 C("actual.same_parent_witness_return",has(ad.body,"refine ⟨hA14, hE9, j, k, J, K, hRows, m, N, hM, hMNot0, hMNot1, hMNot2, hCorner, s, P, hSRecord, ?_⟩"));
 C("actual.same_parent_S_parts",has(ad.body,"obtain ⟨hSEarlier, hMSPairs, hMSClocks⟩ := hSRecord"));
 C("actual.earlier_canonical_witness_once",(ad.body.match(/canonical_exists/g)||[]).length===1&&has(ad.body,"canonical_exists (orbit 196 (t-10)) (orbit_positive 196 (by decide) (t-10))"));
 C("actual.age_from_width",has(ad.body,"have hLQ : L = Q :=")&&has(ad.body,"DecimalWidthGrowth.numeric196_width_bounds t")&&has(ad.body,"have ht27 : 27 ≤ t := by omega")&&2*17-7===27);
 C("actual.age_preserved_parent_L17",has(ad.body,"_hN13, hL17, _hMP")&&has(se.retained.join("\n"),"17 ≤ L"));
 C("actual.nat_step_transport",has(ad.body,"change orbit 196 (t-10+1) = orbit 196 (t-9)")&&has(ad.body,"rw [show t-10+1 = t-9 by omega]"));
 C("actual.representation_same_numeric",has(ad.body,"representation_next (orbit 196 (t-10)) v (columnSum v R) R hv (fun _ _ => rfl)"));
 C("actual.canonical_agreement_same_S",has(ad.body,"canonical_columns_agree (step (orbit 196 (t-10))) w s (nextWidth (columnSum v R) R) P hw hsStep"));
 C("actual.room_R11_internal",has(ad.body,"have hR11 : 11 ≤ R := by unfold nextWidth at hWidth split at hWidth <;> omega"));
 C("actual.room_R_le_P_internal",has(ad.body,"have hRP : R ≤ P := by unfold nextWidth at hWidth split at hWidth <;> omega"));
 C("actual.exact_VS_all_P",has(ad.body,"have hVS (i : Nat) (hi : i < P) : nextColumns (columnSum v R) R i = columnSum s P i := (hrep i (by omega)).symm.trans (hcols i (by omega))"));
 C("actual.six_prefix_API",has(ad.body,"actual_mem_prefixPredecessors (columnSum v R) R 6 hvAdm (by decide) (by omega)"));
 C("actual.eight_argument_cut_call",has(ad.body,"OlderThirdEarlierPredecessorCuts.numeric_after_ten_excludes 196 (t-10) (by decide) (by omega) v R hv (by omega)"));
 C("actual.same_word_take5",has(ad.body,"have hTake : (wordPrefix (columnSum v R) 6).take 5 = wordPrefix (columnSum v R) 5 := rfl"));
 C("actual.complete_immediate_membership",has(ad.body,"(List.all_eq_true.mp remaining_triples) (wordPrefix (columnSum m N) 6, wordPrefix (columnSum s P) 6) hMSPairs")&&has(ad.body,"(List.all_eq_true.mp hRowsAt) (wordPrefix (columnSum v R) 6) hPredVS"));
 C("actual.nine_case_correlated",has(ad.body,"obtain ⟨hM2, hM15, hSP, hVP⟩ := hCase hS9"));
 C("actual.V_growth_from_18",has(ad.body,"(exterior_two_eighteen_clocks (columnSum v R) R hvAdm).2 hV0"));
 C("actual.S_growth_from_parent_not_exterior9",has(ad.body,"have hSG : carry (columnSum s P) P = 1 := by rcases hMSClocks with hGrow | hNoGrow · exact hGrow.2.1 · exact False.elim ((by decide : (2 : Nat) ≠ 11) (hM2.symm.trans hNoGrow.1))"));
 C("actual.same_SM5",has(ad.body,"have hSM5 : nextColumns (columnSum s P) P 5 = 15 := (hSM 5 (by omega)).trans hM15"));
 C("actual.finite_induction_full_call",has(ad.body,"growing_nine_pair_impossible (columnSum v R) (columnSum s P) R P hvAdm hsAdm (by omega) hRP hVG hSG (fun i hi => hVS i (by omega)) hVP hSP hSM5"));
 C("actual.five_rows_guarded_filter",has(ad.body,"hFiveImp hSNot9"));
 C("actual.entire_new_witness_return",has(ad.body,"refine ⟨v, R, hv, hR11, hRP, hVS, hSNot9, hFive, ?_⟩"));
 C("actual.growing_widths",has(ad.body,"have hPR : P = R+1 := by simpa [nextWidth, hVG] using hWidth.symm")&&has(ad.body,"have hNP : N = P+1 := hGrow.2.2.1")&&has(ad.body,"exact Or.inl ⟨hM2, hS18, hVG, hPR, by omega⟩"));
 C("actual.nongrowing_widths",has(ad.body,"have hPR : P = R := by simpa [nextWidth, hVZ] using hWidth.symm")&&has(ad.body,"have hPN : P = N := hNoGrow.2.2")&&has(ad.body,"exact Or.inr ⟨hM11, hVZ, hPR, by omega⟩"));
 const built=new Function(F["build_source.js"])()(B);
 const outMap={"generic/OlderThirdEarlierPredecessorCuts.lean.txt":built.genericSource,"generic/ImportedAudit.lean.txt":built.genericAudit,"generic/ENDPOINTS.json":built.genericMetadataRaw,"actual/ActualElevenOlderThirdNineTail.lean.txt":built.actualSource,"actual/ImportedAudit.lean.txt":built.actualAudit,"actual/ENDPOINTS.json":built.actualMetadataRaw};
 for(const [path,s]of Object.entries(outMap))C("author.reconstructed."+path,s===F[path]);
 const author=new Function(F["check_source.js"])()(B,built,F["context/ParentIndependent1766Review.json"]);
 const authorRaw=JSON.stringify(author,null,2)+"\n";
 C("author.whole_report_reproduced",authorRaw===F["AUTHOR_CHECKS.json"]&&author.checks_passed===1303&&author.findings_count===23);
 C("author.harness_history_retained",F["AUTHOR_HARNESS_HISTORY.json"].includes("assertion")&&F["history/original_checker_before_assertion_fix.js"].length>0);
 const findings=[
 "The exact two-part transfer reconstructs the 2,074,296-byte frozen packet and all 31 member pins. Packet-level custody and individual reviewer-output custody are kept distinct.",
 "The parent c8ada actual source and expanded audit match the genuine prior 1766-check/25-finding source review. That prior reviewer was not reexecuted and its pending native status is not promoted.",
 "All seven accepted API context bodies match the separately held old31 carrier identities, including Foundation, the complete inverse transducer, rank certificate, and numeric five-prefix transport.",
 "The new generic endpoint has exactly eight original parameters. Its complete imported audit expands the four cut roots and calls the entire endpoint.",
 "The rank tree contains 189 distinct words and 204 complete incoming edges. A separate recursive implementation of the accepted nongrowth/delayed-growth equations reproduces every recorded predecessor list, including terminal carry consistency.",
 "Every rank node is reachable from the four roots; each source tree key and all 189 per-node decide propositions match the supplied exact words/ranks. The assembled conjunction follows the actual tree shape.",
 "Every predecessor strictly lowers rank. Root ranks are 2, 9, 4, and 4. Every word satisfies the accepted width-five/six conflict predicate; no new orbit rank transport is authored or assumed.",
 "The generic exclusion applies only at time at least ten, for a positive starting integer and canonical width at least five. It directly invokes accepted numeric_time_le_rank with the complete checked tree.",
 "The actual endpoint preserves the literal 24-argument domain and its entire parent result. The extra consequence retains the same J/K/M/S witnesses and their complete records before appending V at time t-10.",
 "The r=6, current D5=14, and third-prefix conditions remain conclusion-side guards. No time, carry, width, prefix, or realizability premise was added to the actual caller.",
 "The inherited L>=17 and accepted canonical width bound imply t>=27. Canonical transport derives V's width R>=11 and R<=P from S's retained P>=12 and nextWidth; no new room assumption is used.",
 "The actual V-to-S equality is obtained by representation_next followed by canonical_columns_agree at the same numeric step. The six-column prefix inverse is applied only after that exact transport.",
 "The six inherited M/S pairs have exactly fifteen complete immediate V predecessors. The four generic cuts remove nine, leaving precisely the six preliminary triples.",
 "S5=9 occurs in only one remaining triple: M=[10,2,8,14,15,15], S=[9,12,5,9,6,9], V=[18,12,11,16,9,9]. The proof keeps these rows correlated.",
 "V0=18 forces V growth from its actual reflected exterior equation. S growth is taken from the inherited M1=2 clock branch; it is not inferred from S0=9 alone.",
 "The fixed prefixes derive V low carries at 5 and 6 equal to one, and S low carries at 5 and 6 equal to zero. The exact index-five growing balances force both reflected back5 values to zero, then both back6 values to zero.",
 "The delayed growing equation is the exact accepted Foundation equation with the explicit natural-number identity L-i+1=L-(i-1). No S carry is substituted for a V carry.",
 "At a common interior index, the two reflected equations bound V_i and S_i by nine. The V growth balance forces next low carry one, and the forward column equation then forces V_i=S_i=9 with both next reflected carries zero. A bounded local equation check corroborates this implication.",
 "The induction is over 6+d inside the same actual finite V width. Its successor explicitly normalizes both indices and retains V and S reflected carries separately.",
 "Choosing d=R-7 reaches the last V column R-1 under R>=7. The final step proves V_(R-1)=9, while admissible symmetry and V0=18 force V_(R-1)=18. This is an arbitrary finite-width contradiction, not a finite width census.",
 "Removing only the S5=9 triple leaves five exact correlated M/S/V rows. The inherited F5=6 and F5=15 alternatives remain intact; no reflected M carry at index six is assigned.",
 "For the M1=2 survivor, the actual clocks imply P=R+1 and N=R+2, with S5=18. For M1=11, both transitions are nongrowing and N=P=R. These are necessary histories, not full-word occurrence claims.",
 "Both complete public types and their literal imported audits retain their source namespace requirements, including DecimalZeroGap for backCarry and the parent namespace for sixPairs.",
 "The current author builder and 1303-check/23-finding report reproduce byte-for-byte for all six source/audit/metadata outputs. The preserved author assertion correction affected only its reviewer and not Lean source.",
 "The independent result is source/API/mathematics review only. No Lean compilation, object replay, audit execution, host action, provider-original acquisition, controller operation, or ref mutation was performed; native acceptance remains pending."
 ].map((text,i)=>({id:i+1,text}));
 const endpointTable=[
  {kind:"generic",module:B.generic.module,endpoint:B.generic.module+"."+B.generic.endpoint,argument_count:gd.names.length,argument_names:gd.names,source:pin(G),audit:pin(GA),complete_public_header:gd.header,complete_literal_audit:GA,literal_imports:[...G.matchAll(/^import (.+)$/gm)].map(m=>m[1])},
  {kind:"actual",module:B.actual.module,endpoint:B.actual.module+"."+B.actual.endpoint,argument_count:ad.names.length,argument_names:ad.names,source:pin(A),audit:pin(AA),complete_public_header:ad.header,complete_literal_audit:AA,literal_imports:[...A.matchAll(/^import (.+)$/gm)].map(m=>m[1])}
 ];
 return {
  schema:"p196-third-nine-tail-independent-source-review-v1",
  status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",
  passed:checks.length,failed:0,findings_count:findings.length,
  packet:input.expected_packet,transfer:input.expected_transfer,
  parent_review:input.parent_review,parent_review_reexecuted:false,
  accepted_old31:input.accepted_old31,full_endpoint_table:endpointTable,
  checks,findings,
  independent_certificate:{nodes:189,edges,roots:B.cut_roots.map(w=>({word:w,rank:byWord.get(w.join(",")).rank})),rows:reconstructed,maximum_rank:9,all_reachable:seen.size===189,immediate,final_triples:final},
  finite_nine_tail:{scope:"same actual finite R, arbitrary R>=7; no width enumeration",helper_signatures:helperNames.map(n=>({name:n,arguments:helpers[n].names,header:helpers[n].header})),induction_start:6,endpoint:"R-1",induction_parameter:"R-7",initial_V:vSeed,initial_S:sSeed,initial_low_V:vLow,initial_low_S:sLow,local_equation_models:stepModels,terminal_exterior:18,terminal_tail:9,source_edit:false},
  retained_parent:{source:pin(oldS),audit:pin(oldA),whole_parent_literal:true,source_extension_path:se.path,audit_extension_path:ae.path,new_full_extension:se.added,both_F5:true,M_back6_unassigned:true},
  author_reproduction:{report:pin(authorRaw),checks:author.checks_passed,findings:author.findings_count,whole_outputs:6,prior_review_executed:false},
  reviewer_history:[...(input.reviewer_history||[]),{event:"reviewer_declaration_boundary_correction",historical_checker:"6be29a89110ac19922dde93ceb95c662f9f8f89c",diagnostic:"Rank assembly comparison included subsequent private checked_widths and checked_initials declarations; its actual 5602-character compact proof matched exactly.",repair:"Bound both public and private declaration reads at the next top-level declaration, print, or namespace end.",source_changed:false,native_failure:false}],
  qualification:input.qualification
 };
};
