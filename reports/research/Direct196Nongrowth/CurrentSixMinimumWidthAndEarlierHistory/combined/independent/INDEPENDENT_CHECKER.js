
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

function review(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),cp=compact;
 const ok=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const ev=x=>typeof x==="string"&&H.utf8(x).length>768?{text_pin:pin(x)}:Array.isArray(x)?x.map(ev):x&&typeof x==="object"?Object.fromEntries(Object.entries(x).map(([k,v])=>[k,ev(v)])):x;
 const equal=(name,a,b)=>ok(name,eq(a,b),{actual:ev(a),expected:ev(b)});
 const same=(name,a,b)=>ok(name,cp(a)===cp(b),{actual:pin(a),expected:pin(b)});
 ok("hash helper SHA256 empty known vector",H.sha256(H.utf8(""))==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
 ok("hash helper Git empty known vector",H.gitBlob(H.utf8(""))==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391");
 equal("immutable independent hash helper",pin(input.hash_helper),input.hash_helper_pin);
 equal("candidate complete raw packet",pin(input.candidate.raw),input.candidate.pin);
 const packet=JSON.parse(input.candidate.raw),files=Object.fromEntries(packet.files.map(f=>[f.path,f.content]));
 ok("exact fourteen unique packet members",packet.files.length===14&&Object.keys(files).length===14);
 for(const f of packet.files){
  const p=pin(f.content);
  equal("member byte count "+f.path,p.bytes,f.bytes);
  equal("member SHA256 "+f.path,p.sha256,f.sha256);
  equal("member Git blob "+f.path,p.git_blob,f.git_blob);
 }
 const source=files["ActualElevenCurrentSixMinimumWidth.lean.txt"],audit=files["ImportedAudit.lean.txt"];
 equal("fixed source pin",pin(source),input.expected.source);
 equal("fixed full2 audit pin",pin(audit),input.expected.audit);
 equal("unchanged source-only candidate status",packet.status,"SOURCE_ONLY_UNCOMPILED");
 equal("candidate endpoint and argument counts",[packet.full_endpoint_count,packet.public_argument_counts],[2,[24,6]]);
 const metadata=JSON.parse(files["ENDPOINTS.json"]),authorInput=JSON.parse(files["AUTHOR_INPUTS.json"]);
 equal("metadata source",metadata.source,pin(source));equal("metadata audit",metadata.audit,pin(audit));
 equal("metadata module",metadata.module,input.expected.module);
 equal("metadata full2",[metadata.full_endpoint_count,metadata.public_argument_counts],[2,[24,6]]);
 const srcs=[["Middle","actual196_older_middle_forces_eight"],["FirstWidth","actual196_first_older_width_sixteen"],["ThirdGrowing","actual196_older_third_growing_sixth"]];
 const ds=srcs.map(([k,n])=>decl(files["suppliers/"+k+".lean.txt"],"theorem "+n));
 const publicNames=input.expected.public_names;
 const ss=publicNames.map(n=>decl(source,"theorem "+n));
 const apos=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
 equal("exactly two audit examples",apos.length,2);
 const aa=apos.map(i=>decl(audit,"example",i));
 const sourcePublic=[...trimComments(source).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
 equal("only intended public declarations",sourcePublic,publicNames);
 equal("no private theorem or definition introduced",[/^private theorem\b/gm,/^def\b/gm].map(r=>[...trimComments(source).matchAll(r)].length),[0,0]);
 const args24="t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent".split(" ");
 equal("source24 argument order",ss[0].names,args24);
 equal("audit24 argument order",aa[0].names,args24);
 equal("source6 exact argument order",ss[1].names,["t","d","L","hd","hL","hCurrent"]);
 equal("audit6 exact argument order",aa[1].names,ss[1].names);
 for(const [label,d]of[["source24",ss[0]],["audit24",aa[0]],...ds.map((d,i)=>[srcs[i][0]+"24",d])]){
  same("unchanged full24 domain "+label,d.domain,ds[0].domain);
  equal("full24 binder names "+label,d.names,args24);
 }
 same("full6 source/audit complete domain",ss[1].domain,aa[1].domain);
 const expectedSixDomain="(t : Nat) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L) (hCurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,6,14])";
 same("full6 domain has no older-family, age, palindrome or supplied predecessor premise",ss[1].domain,expectedSixDomain);
 for(let i=0;i<2;i++){
  equal("metadata complete source type "+i,metadata.endpoints[i].full_type,ss[i].header);
  equal("metadata complete audit type "+i,metadata.endpoints[i].audit_full_type,aa[i].header);
  equal("metadata full argument list "+i,metadata.endpoints[i].arguments,ss[i].names);
  ok("balanced source header "+i,topAt(ss[i].header,"\u0000")===-1);
  ok("balanced audit header "+i,topAt(aa[i].header,"\u0000")===-1);
 }
 const parentAudit=decl(files["suppliers/MiddleAudit.lean.txt"],"example");
 const trees=ss.map(d=>prop(d.result)),atrees=aa.map(d=>prop(d.result)),mt=prop(ds[0].result);
 equal("source24 result has explicit retained parent conjunction",trees[0].kind,"and");
 equal("audit24 result has explicit retained parent conjunction",atrees[0].kind,"and");
 equal("literal complete source parent inverse",outer(trees[0].left.raw),outer(ds[0].result));
 equal("literal complete expanded audit parent inverse",outer(atrees[0].left.raw),outer(parentAudit.result));
 const extra="r = 6 → columnSum d L 5 = 14 → 16 ≤ L ∧ (wordPrefix (columnSum c C) 5 = [4,11,15,10,11] ∨ wordPrefix (columnSum c C) 5 = [4,14,2,16,8]) ∧ (wordPrefix (columnSum c C) 5 = [4,14,2,16,8] → 17 ≤ L)";
 same("complete new source guarded result",trees[0].right.raw,extra);
 same("complete new audit guarded result",atrees[0].right.raw,extra);
 same("full6 literal source/audit result",ss[1].result,aa[1].result);
 const extraTree=afterArrows(trees[0].right,["r = 6","columnSum d L 5 = 14"]);
 const newFields=spine(extraTree);
 equal("new guarded consequence field count",newFields.length,3);
 same("new guarded lower width field",newFields[0].raw,"16 ≤ L");
 const H1="wordPrefix (columnSum c C) 5 = [4,11,15,10,11]",H3="wordPrefix (columnSum c C) 5 = [4,14,2,16,8]",HM="wordPrefix (columnSum c C) 5 = [4,14,2,16,6]";
 same("new guarded exact two-prefix disjunction",newFields[1].raw,H1+" ∨ "+H3);
 same("third width guard preserved",newFields[2].raw,H3+" → 17 ≤ L");
 const older=mt.left;
 same("middle guard binds the same c/C and r",mt.right.raw,HM+" → r = 8");
 const olderExist=project(older,[2,2]);
 equal("hParent.2.2 is the original j/J existential",olderExist.kind,"exists");
 same("same j/J binder",olderExist.binders,"(j : Nat → Nat) (J : Nat)");
 same("same j/J canonical field",olderExist.body.left.raw,"Canonical (orbit 196 (t-6)) j J");
 const branches=olderExist.body.right;
 equal("original two branches are retained",branches.kind,"or");
 same("hFirst.2.2.1 is precisely first prefix",project(branches.left,[2,2,1]).raw,H1);
 equal("older branch is the g/h/G/H existential",branches.right.kind,"exists");
 same("original older witness binders",branches.right.binders,"(g h : Nat → Nat) (G H : Nat)");
 const olderFields=spine(branches.right.body);
 const oldExpected=["Canonical (orbit 196 (t-7)) g G","Canonical (orbit 196 (t-8)) h H","columnSum f U 1 = 16","columnSum f U 2 = 13","6 ≤ J","6 ≤ G","9 ≤ H","J = C","G = J","G = H+1","L = H+4"];
 for(let i=0;i<oldExpected.length;i++)same("original older tuple projection "+i,olderFields[i].raw,oldExpected[i]);
 equal("hPairs is exactly the twelfth conjunction field",olderFields[11].kind,"or");
 same("hPairs middle-prefix projection",olderFields[11].left.left.raw,HM);
 same("hPairs third-prefix projection",olderFields[11].right.left.raw,H3);
 same("hPairs middle j prefix retained",olderFields[11].left.right.raw,"wordPrefix (columnSum j J) 5 = [2,7,1,8,3]");
 same("hPairs third j prefix retained",olderFields[11].right.right.raw,"wordPrefix (columnSum j J) 5 = [2,7,1,8,4]");
 const ft=prop(ds[1].result),fg=afterArrows(ft.right,["r = 6","columnSum d L 5 = 14",H1]);
 same("first-width supplier has exact final pair",fg.raw,"13 ≤ C ∧ 16 ≤ L");
 same("first-width .2 supplies exact L lower bound",fg.right.raw,"16 ≤ L");
 const tt=prop(ds[2].result),tg=afterArrows(tt.right,["r = 6","columnSum d L 5 = 14",H3]),tf=spine(tg);
 equal("third result begins with A5/E5 and one j/k/J/K existential",tf.map(x=>x.kind),["atom","atom","exists"]);
 same("third A5 field",tf[0].raw,"columnSum a V 5 = 14");
 same("third E5 field",tf[1].raw,"columnSum e W 5 = 9");
 same("third same inner witness binder",tf[2].binders,"(j k : Nat → Nat) (J K : Nat)");
 equal("third complete j/k rows retained before m/N",tf[2].body.kind,"and");
 const mExist=tf[2].body.right;equal("third following node is m/N existential",mExist.kind,"exists");
 same("third m/N binder",mExist.binders,"(m : Nat → Nat) (N : Nat)");
 const mf=spine(mExist.body),mExpected=["Canonical (orbit 196 (t-8)) m N","K = N+1","L = N+4","13 ≤ N","17 ≤ L"];
 for(let i=0;i<mExpected.length;i++)same("third width tuple field "+i,mf[i].raw,mExpected[i]);
 const proof0=ss[0].body,proof1=ss[1].body;
 const wantArgs=args24.join(" ");
 for(const [k,n]of srcs){
  const ns={Middle:"ActualElevenOlderMiddleEight",FirstWidth:"ActualElevenFirstMinimumWidth",ThirdGrowing:"ActualElevenOlderThirdGrowingSixth"}[k];
  const re=new RegExp(ns+"\\."+n+"\\s+([^\\n]+)","g"),calls=[...proof0.matchAll(re)];
  equal("one call to "+k,calls.length,1);
  equal("same24 ordered call "+k,calls[0]?.[1].trim(),wantArgs);
 }
 const required0=[
  "refine ⟨hMiddle, ?_⟩","intro hrSix hD5","have hParent := hMiddle.1",
  "hAll.2 hrSix hD5 hThird","exact hL17",
  "obtain ⟨j, J, _hj, hBranches⟩ := hParent.2.2",
  "rcases hBranches with hFirst | hOlder","exact Or.inl hFirst.2.2.1",
  "rcases hPairs with ⟨hMiddlePrefix, _⟩ | ⟨hThirdPrefix, _⟩",
  "have hEight := hMiddle.2 hMiddlePrefix","exact Or.inr hThirdPrefix",
  "(hFirstAll.2 hrSix hD5 hFirst).2","have hL17 := hThirdWidth hThird",
  "exact ⟨hL16, hSplit, hThirdWidth⟩"
 ];
 for(const [i,q]of required0.entries())ok("primary source proof site "+i,proof0.includes(q),q);
 ok("primary proof preserves supplied canonical rows without new selection",!proof0.includes("canonical_exists"));
 const olderClock=project(older,[1,1]),clockFields=spine(olderClock);
 equal("hOlder.1.1 exact five-field clock block",clockFields.length,5);
 same("direct hLC is its third field",clockFields[2].raw,"L = C+3");
 const expectedRows=[["c","C","hc",5],["b","B","hb",4],["f","U","hf",3],["a","V","ha",2],["e","W","he",1]];
 equal("five and only five canonical selections",(proof1.match(/\bcanonical_exists\b/g)||[]).length,5);
 equal("five and only five orbit positivity uses",(proof1.match(/\borbit_positive\b/g)||[]).length,5);
 for(const [r,w,h,time]of expectedRows){
  const span="obtain ⟨"+r+", "+w+", "+h+"⟩ := canonical_exists (orbit 196 (t-"+time+")) (orbit_positive 196 (by decide) _)";
  ok("actual canonical construction "+r,cp(proof1).includes(cp(span)),{row:r,width:w,hypothesis:h,time_offset:time});
 }
 equal("direct getter extraction exactly six",(proof1.match(/congrArg \(fun w : Word => w\[\d\]!\) hCurrent/g)||[]).length,6);
 const prefix=[1,7,15,11,6,14];
 for(let i=0;i<6;i++){
  ok("same hCurrent coordinate extraction "+i,proof1.includes("have h"+i+" := congrArg (fun w : Word => w["+i+"]!) hCurrent"));
  ok("definitional coordinate normalization "+i,proof1.includes("change columnSum d L "+i+" = "+prefix[i]+" at h"+i));
 }
 ok("five-column equality uses only extracted coordinates",proof1.includes("rw [h0,h1,h2,h3,h4]"));
 ok("direct exact24 call at r6",cp(proof1).includes(cp("actual196_current_six_width_and_older_split t c b f a e d C B U V W L 6 hc hb hf ha he hd hL (by decide) (by decide) hFive")));
 ok("direct sixth condition is same h5",proof1.includes("have hResult := hAll.2 rfl h5"));
 ok("direct complete older projection",proof1.includes("have hOlder := hAll.1.1"));
 ok("direct width pattern matches parsed five-field node",proof1.includes("obtain ⟨_hClock, _hHolder, hLC, _hClock5, _hQuad⟩ := hOlder.1.1"));
 ok("same c/C and all split/conditional fields returned",proof1.includes("exact ⟨hResult.1, c, C, hc, hLC, hResult.2⟩"));
 const dt=trees[1];same("direct unconditional width",dt.left.raw,"16 ≤ L");
 equal("direct single existential",dt.right.kind,"exists");same("direct witness binder",dt.right.binders,"(c : Nat → Nat) (C : Nat)");
 const df=spine(dt.right.body);
 equal("direct witness complete four fields",df.length,4);
 same("direct canonical witness matches t-5",df[0].raw,"Canonical (orbit 196 (t-5)) c C");
 same("direct exact older width relation",df[1].raw,"L = C+3");
 same("direct returned split matches source24",df[2].raw,newFields[1].raw);
 same("direct returned third guard matches source24",df[3].raw,newFields[2].raw);
 for(const [key,p]of Object.entries(input.accepted_context)){
  equal("accepted context pin "+key,pin(p.raw),p.pin);
 }
 const foundation=input.accepted_context.foundation.raw,actualPrefix=input.accepted_context.actual_prefix.raw;
 equal("author Foundation bytes match independent accepted context",authorInput.foundation,foundation);
 const ce=decl(foundation,"theorem canonical_exists"),op=decl(foundation,"theorem orbit_positive");
 same("canonical_exists exact public domain",ce.domain,"(n : Nat) (hn : 0 < n)");
 same("canonical_exists exact conclusion",ce.result,"∃ d L, Canonical n d L");
 same("orbit_positive exact domain",op.domain,"(n : Nat) (hn : 0 < n) (k : Nat)");
 same("orbit_positive all natural times",op.result,"0 < Lychrel196.orbit n k");
 ok("accepted segment recursion supports literal getter reduction",actualPrefix.includes("| 0 => []")&&actualPrefix.includes("| n + 1 => q start :: segment q (start + 1) n"));
 ok("wordPrefix is exact segment from index zero",actualPrefix.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
 ok("no new age assumption or time subtraction rewrite in direct proof",!/\b(?:htAge|hAge|hTime|omega|omega\b)\b/.test(proof1));
 for(const [tag,r]of Object.entries(input.prior_reviews)){
  equal("genuine prior report bytes "+tag,pin(r.raw),r.pin);
  const rr=JSON.parse(r.raw),file=tag==="middle"?"Middle":"FirstWidth";
  equal("prior source authority "+tag,rr.source,pin(files["suppliers/"+file+".lean.txt"]));
  equal("prior audit authority "+tag,rr.audit,pin(files["suppliers/"+file+"Audit.lean.txt"]));
  equal("prior no failed checks "+tag,rr.failed,0);
  equal("prior executed check count "+tag,rr.passed,tag==="middle"?70:133);
 }
 equal("third current frozen packet",metadata.third_current_packet,authorInput.third_current_packet);
 equal("third source exact current R1 pin",pin(files["suppliers/ThirdGrowing.lean.txt"]),input.expected.third_source);
 equal("third expanded audit exact current R1 pin",pin(files["suppliers/ThirdGrowingAudit.lean.txt"]),input.expected.third_audit);
 equal("third peer in frozen packet remains pending",metadata.third_peer,"PENDING");
 const thirdAudits=[...files["suppliers/ThirdGrowingAudit.lean.txt"].matchAll(/^example\b/gm)].map(m=>decl(files["suppliers/ThirdGrowingAudit.lean.txt"],"example",m.index));
 const ta=thirdAudits.find(d=>d.names.length===24);
 ok("current third audit contains full24 domain",!!ta&&cp(ta.domain)===cp(ds[2].domain));
 const tar=afterArrows(prop(ta.result).right,["r = 6","columnSum d L 5 = 14",H3]);
 const tam=spine(tar)[2].body.right;
 same("current third audit retains exact L17 field",spine(tam.body)[4].raw,"17 ≤ L");
 const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 equal("three literal imports",imports,input.expected.imports);
 equal("audit imports this exact module",[...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[input.expected.module]);
 for(const word of ["DecimalDigits","FoldedDecimal","Lychrel196","OverflowCarryNormalization","CarryHistory","DecimalPrefixObstruction","SevenColumnProjection","SevenColumn.Certificate","DecimalZeroGap"])
  ok("namespace is open in both files "+word,[source,audit].every(s=>s.split("\n").filter(x=>x.startsWith("open ")).join(" ").split(/\s+/).includes(word)));
 ok("audit explicitly opens the parent namespace",audit.includes("open P196.Direct196Nongrowth\n"));
 for(const option of ["set_option autoImplicit false","set_option Elab.async false"])
  ok("retained exact source/audit option "+option,source.includes(option)&&audit.includes(option));
 ok("source resource options unchanged",source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000"));
 for(const [k,s]of[["source",source],["audit",audit]]){
  const clean=trimComments(s);
  ok("no holes/custom axioms/trust bypass "+k,!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b|implemented_by|warningAsError\s+false/.test(clean));
  equal("exact full2 axiom query names "+k,[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),publicNames.map(n=>k==="source"?n:input.expected.module+"."+n));
 }
 for(let i=0;i<2;i++){
  const call="exact "+input.expected.module+"."+publicNames[i]+" "+ss[i].names.join(" ");
  ok("audit exact complete application "+i,cp(aa[i].body).includes(cp(call)));
 }
 const author=new Function(files["AUTHOR_CHECKER.js"]+";return review;")()(authorInput);
 equal("author report exact independent replay",JSON.stringify(author,null,2)+"\n",files["AUTHOR_REPORT.json"]);
 const findings=[
  "The new full24 domain is exactly the existing middle-parent domain; r=6 and D5=14 remain conclusion-side guards.",
  "Both source and expanded audit retain the complete middle-r8 parent literally, including all canonical rows, clocks, finite tables and older existential branches.",
  "All three imported full24 calls use the identical ordered t,c,b,f,a,e,d,C,B,U,V,W,L,r and canonical hypotheses.",
  "The original hParent.2.2 projection is exactly the j/J existential; no substituted older witness is introduced by the full24 composition.",
  "The original first-branch projection hFirst.2.2.1 is exactly the first H prefix.",
  "The twelfth conjunction of the g/h/G/H record is exactly the middle/third prefix disjunction used by hPairs.",
  "The middle family is inconsistent with r=6 because the unchanged middle supplier forces r=8 on that same c/C prefix.",
  "The first family obtains L>=16 from the complete current-r6/D5=14 first-width supplier; no stronger domain is supplied.",
  "The third supplier's tuple contains the entire j/k row record before m/N, and the extracted hL17 is exactly its fifth m/N field.",
  "The result preserves both surviving first and third families and makes L>=17 conditional on the third family.",
  "The direct endpoint has exactly six inputs: t,d,L,current Canonical,L>=6 and the literal six-column prefix.",
  "canonical_exists and orbit_positive are accepted total APIs for all natural time indices, so five predecessors can be constructed without an added age premise.",
  "All five canonical selections refer to the same ordinary196 orbit at t-5,t-4,t-3,t-2,t-1; no arbitrary integer model is substituted.",
  "The six list projections unfold the accepted wordPrefix/segment definitions and recover precisely D0..D5 = 1,7,15,11,6,14.",
  "The direct application supplies r=6 internally and uses the same extracted D5=14.",
  "The direct hOlder.1.1 tuple has five fields; its third field is exactly L=C+3.",
  "The direct conclusion returns the same constructed c/C together with the complete first/third split and conditional L>=17.",
  "The imported audit contains complete literal full24 and full6 types and two exact public axiom queries; no endpoint is hidden behind an abbreviation.",
  "Prior middle70 and first133+15 source reviews are hash-bound and reused without repeating supplier proofs.",
  "The frozen third15ad source/audit are bound exactly; its separate peer/native status is not promoted by this composition review.",
  "This report executes DATA/static/API checks and reviews the proof composition; it does not constitute Lean compilation, same-object replay or axiom-output validation.",
  "Rank2/d49 research remains outside these three imports and outside the reviewed mathematical scope."
 ];
 const failed=checks.filter(c=>!c.pass);
 return{
  schema:"p196-current-six-combined-independent-review-v1",
  status:failed.length?"FAIL_INDEPENDENT_SOURCE_API_REVIEW":"PASS_INDEPENDENT_SOURCE_API_COMPOSITION_ONLY",
  reviewer:"/root/direct196_frontier",packet:pin(input.candidate.raw),source:pin(source),audit:pin(audit),
  module:input.expected.module,public_argument_counts:[24,6],full_endpoint_count:2,
  full_endpoints:ss.map((d,i)=>({name:input.expected.module+"."+publicNames[i],arguments:d.names,source_type:d.header,audit_type:aa[i].header})),
  literal_parent_inverse:{source:true,audit:true,parent_source:pin(files["suppliers/Middle.lean.txt"]),parent_audit:pin(files["suppliers/MiddleAudit.lean.txt"])},
  supplier_calls:srcs.map(([k,n],i)=>({module:input.expected.imports[i],endpoint:n,arguments:ds[i].names,source:pin(files["suppliers/"+k+".lean.txt"]),audit:pin(files["suppliers/"+k+"Audit.lean.txt"])})),
  prior_reviews:Object.fromEntries(Object.entries(input.prior_reviews).map(([k,v])=>[k,v.pin])),
  third_dependency:{packet:metadata.third_current_packet,source:input.expected.third_source,audit:input.expected.third_audit,frozen_peer_status:metadata.third_peer,qualification:"Composition checked against its exact full24 API; separate source peer review/native admission not inferred."},
  checks,passed:checks.length-failed.length,failed:failed.length,failures:failed,
  findings_count:findings.length,findings,
  author_replay:{passed:author.passed,failed:author.failed,exact_report:true},
  scope:{source_changes:0,host:0,native:0,provider_originals:0,controllers:0,refs:0,main:0},
  custody_qualification:"Complete candidate and prior report raw blobs were read back. Every embedded member was independently hash-bound; this is not a claim of a fresh separate remote readback of each member blob.",
  conclusion:"SOURCE_ONLY_UNCOMPILED; no occurrence, global P196 resolution or new native acceptance is claimed."
 };
}
