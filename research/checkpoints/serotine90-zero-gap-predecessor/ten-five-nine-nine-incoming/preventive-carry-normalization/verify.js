function verifyPreventive10599(input) {
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);


const checks=[];
function ck(name,ok){checks.push({name,pass:!!ok});}
function decl(s,name){
 const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m");
 const m=re.exec(s);if(!m)throw Error("Missing declaration "+name);
 const tail=s.slice(m.index),next=/\n(?:private )?(?:theorem|def) |\n#print axioms |\nend P196\./.exec(tail);
 return next?tail.slice(0,next.index):tail;
}
for(const f of input.delta.files){
 let x=f.before;
 for(const st of f.stages){
  ck(f.name+":before:"+st.label,git(x)===st.before_git_blob);
  const positions=[];let at=0;
  while((at=x.indexOf(st.old,at))!==-1){positions.push(at);at+=st.old.length;}
  ck(f.name+":positions:"+st.label,JSON.stringify(positions)===JSON.stringify(st.positions)&&positions.length===st.occurrences);
  x=x.split(st.old).join(st.new);
  ck(f.name+":after:"+st.label,git(x)===st.after_git_blob);
 }
 ck(f.name+":whole-forward",x===f.after);
 for(const st of [...f.stages].reverse()){
  let y=x;
  for(let j=st.positions.length-1;j>=0;j--){
   const p=st.positions[j]+j*(st.new.length-st.old.length);
   if(y.slice(p,p+st.new.length)!==st.new)throw Error("Inverse position "+st.label);
   y=y.slice(0,p)+st.old+y.slice(p+st.new.length);
  }
  x=y;if(git(x)!==st.before_git_blob)throw Error("Inverse identity "+st.label);
 }
 ck(f.name+":whole-inverse",x===f.before);
}
const old=input.delta.files[0].before, neu=input.delta.files[0].after;
ck("original37ea",git(old)==="37ea4aad1ae90e2a65699c4c32abfac387da3ad4");
ck("selectedsource",git(neu)==="ba788edc1f94f8abe57de6ec3d8a7662e0111fbb");
for(const n of ["NongrowingProfile","GrowingProfile","SecondTail","SecondProfile","TwoIncomingCases",
 "actual_column_bounds","actual_nongrowing_cell","growing_successor_emission",
 "growing_width_three_mirror","nearest_all_clock_profile","two_incoming_ten_five_nine_nine_cases"])
 ck("unchanged:"+n,decl(old,n)===decl(neu,n));
for(const n of ["nearest_nongrowing_profile","nearest_growing_profile","second_nongrowing_profile"]){
 const a=decl(old,n),b=decl(neu,n);
 ck("header:"+n,a.slice(0,a.indexOf(" := by"))===b.slice(0,b.indexOf(" := by")));
 for(let k=1;k<=4;k++)ck("actual-bound:"+n+":"+k,
  b.includes("have hlow"+k+" := carry_bounded q L hq.2.2.1 "+k+" (by omega)"));
 ck("width-bound:"+n,a.includes("(hL : 4 ≤ L)"));
}
ck("imports/options/definitions",old.slice(0,old.indexOf("private theorem actual_column_bounds"))===neu.slice(0,neu.indexOf("private theorem actual_column_bounds")));
ck("no added scalar lemma or private declarations",
 [...old.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]).join("|")===
 [...neu.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]).join("|"));
ck("no holes or unsafe proof commands",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(neu));
ck("source14stages16positions",input.delta.files[0].stages.length===14&&input.delta.files[0].stages.reduce((a,x)=>a+x.occurrences,0)===16);
ck("api1stage2positions",input.delta.files[1].stages.length===1&&input.delta.files[1].stages[0].occurrences===2);
const oa=JSON.parse(input.delta.files[1].before),na=JSON.parse(input.delta.files[1].after);
ck("all public API payloads unchanged",JSON.stringify(oa).split("37ea4aad1ae90e2a65699c4c32abfac387da3ad4").join("ba788edc1f94f8abe57de6ec3d8a7662e0111fbb")===JSON.stringify(na));
ck("numeric source exact",git(input.numeric)==="a721abf6a487bf1b5b31e2ccbb5b186e5252f22d");
ck("generic imported audit exact",git(input.generic_audit)==="04638cc88502ae6fe37c3a1510f53cbc68f4eaa8");
ck("numeric imported audit exact",git(input.numeric_audit)==="5a8d4d809a62c957fc46894eb2736386f7dbe5c8");
ck("full13/10/10",JSON.stringify(na.endpoints.map(x=>x.args.length))==="[13,10,10]");
ck("preventive not native outcome",input.delta.context.this_source_observed_native_failure===false&&input.delta.preserved.native_runs===0);
return {schema:"p196-10599-preventive-low-carry-author-checks-v1",
 status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",passed:checks.filter(x=>x.pass).length,
 failed:checks.filter(x=>!x.pass),checks,native_executions:0,scalar_enumerations:0};
}
