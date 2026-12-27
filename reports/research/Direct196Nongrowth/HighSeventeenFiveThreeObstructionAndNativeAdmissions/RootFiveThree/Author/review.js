function reviewOneFourFiveThree(input){
 const {H,U}=new Function(input.engine+"return {H,U};")();
 const checks=[],findings=[],ck=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,ok:true});};
 for(const[n,f]of Object.entries(input.files)){const p=H.textPin(f.raw);ck(n+" complete identity",p.bytes===f.pin.bytes&&p.sha256===f.pin.sha256&&p.git_blob===f.pin.git_blob);}
 for(const x of input.modules){
  const s=input.files[x.role+"_source"].raw,a=input.files[x.role+"_audit"].raw,z=U.signature(s,x.endpoint);
  ck(x.role+" full arity",z.names.length===x.arity);
  ck(x.role+" imported full example",a.includes("example"+z.binderText+" : "+z.returnType+" := by\n  exact "+x.module+"."+x.endpoint+" "+z.names.join(" ")));
  ck(x.role+" no proof escape",!(/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s)));
  ck(x.role+" exact axiom query",a.includes("#print axioms "+x.module+"."+x.endpoint));
 }
 const point=input.files.point_source.raw,older=input.files.older_source.raw;
 for(const n of["back_bit","nongrowing_balance","column_constraints"])ck("point reused native helper "+n,U.decl(point,n)===U.decl(input.files.native_helper.raw,n));
 for(const n of["back_bit","growing_balance","nongrowing_balance","column_constraints"])ck("older reused helper "+n,U.decl(older,n)===U.decl(input.files.older_template.raw,n));
 const p=U.signature(point,input.modules[0].endpoint),o=U.signature(older,input.modules[1].endpoint);
 ck("point exact three current low bits",p.binderText.includes("carry k i=0 ∧ carry j i=0 ∧ carry c i=1"));
 ck("point exact three current back bits",p.binderText.includes("backCarry k L i=1 ∧ backCarry j L i=0 ∧ backCarry c L i=0"));
 ck("point exact ten input bound",p.binderText.includes("hKBound : k i≤10"));
 ck("point four exact output bounds",p.returnType==="k i=10 ∧ j i≤1 ∧ c i≤3 ∧ b i≤8");
 ck("older both predecessor phases",o.binderText.includes("m (i-1)=4 ∨ m (i-1)=13"));
 ck("older strict room explicit",o.binderText.includes("hRoom : i+2<N"));
 ck("older only interior growing map needed",o.binderText.includes("hMK : ∀ r, r<N → nextColumns m N r=k r"));
 ck("older exact incoming five/fourteen",o.binderText.includes("hF : f i=5 ∨ f i=14"));
 ck("older exact existing four candidates",o.binderText.includes("f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12"));
 ck("older two conditional refinements",o.returnType.includes("f i=5 → f (i+1)=2 ∨ f (i+1)=11 ∨ f (i+1)=12")&&o.returnType.includes("f i=14 → f (i+1)=2 ∨ f (i+1)=3"));
 ck("no new future guard",!o.binderText.includes("Guard")&&!older.includes("GrowingMatchedNineZeroRay"));
 ck("existing bound10 used twice",(older.match(/OlderHighAdjacentBounds.growing_next_bound_of_matched_previous/g)||[]).length===2);
 ck("existing21 reused in fourteen mode",older.includes("OlderHighAdjacentBounds.three_nongrowing_outputs_from_small_high_pair"));
 ck("new19 applied to exact SAME final column",older.includes("k j c b (N+1) (i+2) hk hj hc"));
 ck("bound normalization before scalar projection",older.includes("change k (i+2)+backCarry m N (i+1)≤10 at hKLastBound"));
 ck("explicit contradiction eight versus nine",older.includes("hBLastUpper : b (i+2)≤8")&&older.includes("hBLastLower : 9≤b (i+2)"));
 const pointRows=[];
 for(let k=0;k<=10;k++)for(let kb=0;kb<=1;kb++)for(let jb=0;jb<=1;jb++)for(let cb=0;cb<=1;cb++){
  if(Math.floor((k+kb)/10)!==1)continue;
  const kn=Math.floor(k/10),j=2*k+kb-10*(kn+1);
  if(j<0||j>18||Math.floor((j+jb)/10)!==0)continue;
  const jn=Math.floor(j/10),c=2*j+jb-10*jn;
  if(c<0||c>18||Math.floor((c+cb)/10)!==0)continue;
  const cn=Math.floor((c+1)/10),b=2*c+1+cb-10*cn;
  ck("complete point row "+[k,kb,jb,cb].join(","),k===10&&j<=1&&c<=3&&b<=8);
  pointRows.push({k,j,c,b,after_back:[kb,jb,cb],after_low:[kn,jn,cn]});
 }
 ck("point complete eight rows",pointRows.length===8);
 function ng(k,low,back,after){
  const kl=Math.floor((k+low[0])/10),j=2*k+low[0]+after[0]-10*(kl+back[0]);if(j<0||j>18)return null;
  const jl=Math.floor((j+low[1])/10),c=2*j+low[1]+after[1]-10*(jl+back[1]);if(c<0||c>18)return null;
  const cl=Math.floor((c+low[2])/10),b=2*c+low[2]+after[2]-10*(cl+back[2]);if(b<0||b>18)return null;
  const bl=Math.floor((b+low[3])/10),f=2*b+low[3]+after[3]-10*(bl+back[3]);if(f<0||f>18)return null;
  if([k,j,c,b].some((v,i)=>Math.floor((v+after[i])/10)!==back[i]))return null;
  return{k,j,c,b,f,after_low:[kl,jl,cl,bl],after_back:after};
 }
 const current=[];
 for(let k=0;k<=18;k++)for(let mask=0;mask<16;mask++){
  const r=ng(k,[1,0,1,0],[0,1,1,0],[0,1,2,3].map(i=>(mask>>i)&1));
  if(r&&(r.f===5||r.f===14))current.push(r);
 }
 ck("two exact current rows",current.length===2&&current.every(x=>x.k===7));
 const five=current.find(x=>x.f===5),fourteen=current.find(x=>x.f===14);
 ck("five inlet complete ports",JSON.stringify(five)===JSON.stringify({k:7,j:15,c:10,b:2,f:5,after_low:[0,1,1,0],after_back:[0,0,1,1]}));
 ck("fourteen inlet complete ports",JSON.stringify(fourteen)===JSON.stringify({k:7,j:16,c:13,b:7,f:14,after_low:[0,1,1,0],after_back:[1,1,0,0]}));
 const mMatched=[];
 for(const previous of[4,13])for(let m=0;m<=18;m++)for(let mbNext=0;mbNext<=1;mbNext++){
  const ml=previous===4?0:1,pb=previous===4?0:1,mb=Math.floor((m+mbNext)/10),mlNext=Math.floor((m+ml)/10);
  if(7+10*(mlNext+pb)!==m+previous+ml+mb)continue;
  ck("matched predecessor row "+[previous,m,mbNext].join(","),m===3+9*mb&&mlNext===mb);
  mMatched.push({previous,m,mb,mbNext,mlNext});
 }
 const next=[];
 for(let k=0;k<=13;k++)for(let mask=0;mask<16;mask++){
  const r=ng(k,five.after_low,five.after_back,[0,1,2,3].map(i=>(mask>>i)&1));
  if(r&&r.f===3)next.push(r);
 }
 ck("five/three next row unique",next.length===1);
 ck("five/three next complete ports",JSON.stringify(next[0])===JSON.stringify({k:3,j:7,c:15,b:11,f:3,after_low:[0,0,1,1],after_back:[1,0,0,1]}));
 const mNext=[];
 for(const previous of[3,12])for(let m=0;m<=18;m++)for(let mbNext=0;mbNext<=1;mbNext++){
  const ml=previous===3?0:1,pb=previous===3?0:1,mb=Math.floor((m+mbNext)/10),mlNext=Math.floor((m+ml)/10);
  if(3+10*(mlNext+pb)!==m+previous+ml+mb)continue;
  ck("next matched zero base "+[previous,m,mbNext].join(","),m===9*mb);
  mNext.push({previous,m,mb,mbNext,mlNext});
 }
 findings.push("New full19 is a universal Lean point bound; complete local integer rows are eight and all have K10/J<=1/C<=3/B<=8.");
 findings.push("The retained one-four inlet admits exactly the F13five and F13fourteen port rows stated in the proof.");
 findings.push("F13five/F14three forces the next matched base0; the existing bound10 then supplies K15<=10.");
 findings.push("Applying new19 at the SAME column gives B15<=8 while reflected carry1 forces B15>=9.");
 findings.push("F13fourteen instead uses existing full21 and bound13 to get B14<=2 and F14<=5; the existing candidate list leaves2/3.");
 findings.push("Both original M predecessor phases remain; strict room is explicit and the growing map needs only its interior.");
 findings.push("No extra palindrome guard, matched-ray argument, or new global/orbit witness is introduced.");
 findings.push("The new18992-row column15 exploration was executed once and only guided discovery; none of its rows is assumed by either Lean theorem.");
 findings.push("This source/interface and bounded scalar review is not Lean compilation; native verification remains pending.");
 return JSON.stringify({schema:"p196-root370-one-four-five-three-author-v1",status:"SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,details:checks,observations:findings,complete_point_rows:pointRows,current_rows:current,matched_previous_rows:mMatched,five_three_next_rows:next,matched_next_rows:mNext,public_arities:[19,30],native:0,old_producer_replays:0,P196:"UNDECIDED"},null,2)+"\n";
}