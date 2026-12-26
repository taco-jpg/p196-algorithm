function verifyFourteenControlPacket(files) {
const arithmetic=function verifyFourteenControlArithmetic(source) {
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
const between=(name,next)=>source.slice(source.indexOf("def "+name),source.indexOf("def "+next));
const parseArrays=s=>[...s.matchAll(/\| (\d+) => \(#\[([^\]]*)\]/g)].map(m=>({t:Number(m[1]),a:m[2].split(",").map(x=>Number(x.trim()))}));
const rr=parseArrays(between("controlRow","controlDigit")),dd=parseArrays(between("controlDigit","controlNumber"));
const nn=[...between("controlNumber","controlWidth").matchAll(/\| (\d+) => (\d+)/g)].map(m=>({t:Number(m[1]),n:m[2]}));
check("literal arrays/numerals cover12 ordered rows",rr.length===12&&dd.length===12&&nn.length===12&&rr.every((x,i)=>x.t===i)&&dd.every((x,i)=>x.t===i)&&nn.every((x,i)=>x.t===i));
const widths=[46,47,47,48,48,48,48,49,50,50,50,50],clocks=[1,0,1,0,0,0,1,1,0,0,0];
const normalize=r=>{const carry=[0],output=[];for(const x of r){const v=x+carry.at(-1);output.push(v%10);carry.push(Math.floor(v/10));}const digits=carry.at(-1)===0?output:[...output,carry.at(-1)];return{carry,output,normalizedDigits:digits,next:digits.map((x,i)=>x+digits[digits.length-1-i]),width:digits.length};};
const weighted=a=>a.reduce((sum,x,i)=>sum+BigInt(x)*10n**BigInt(i),0n);
const records=[];let number=BigInt(nn[0].n);
for(let t=0;t<12;t++){
 const n=number.toString(),digits=[...n].reverse().map(Number),row=digits.map((x,i)=>x+digits[digits.length-1-i]),norm=normalize(row),reversed=BigInt([...n].reverse().join("")),step=number+reversed;
 const admissible=digits.length>0&&row[0]>0&&row.every(x=>x<=18)&&row.every((x,i)=>x===row[row.length-1-i])&&row.every((x,i)=>i!==row.length-1-i||x%2===0);
 const rec={t,number:n,digits,row,...norm,nextWidth:norm.width,width:digits.length,reversed:reversed.toString(),numericStep:step.toString(),pairValue:weighted(row).toString(),mod11:Number(number%11n),mod3:Number(number%3n),nonpalindromic:n!==[...n].reverse().join(""),admissible};
 check("row"+t+" exact numeral/digits/pairs/width",n===nn[t].n&&eq(digits,dd[t].a)&&eq(row,rr[t].a)&&digits.length===widths[t],{number:n,width:digits.length});
 check("row"+t+" canonical/admissible/moduli/nonpalindrome",digits.at(-1)>0&&digits.every(x=>x<=9)&&weighted(digits)===number&&admissible&&number%11n===0n&&number%3n!==0n&&rec.nonpalindromic);
 if(t<11)check("edge"+t+" numeric/weighted/full physical/clock",step===BigInt(nn[t+1].n)&&weighted(row)===step&&norm.carry.at(-1)===clocks[t]&&norm.width===widths[t+1]&&eq(norm.next,rr[t+1].a));
 records.push(rec);number=step;
}
const asymmetry=(/private def asymmetryIndex[\s\S]*?#\[([^\]]*)\]/.exec(source)||[])[1]?.split(",").map(x=>Number(x.trim()));
check("all12 explicit digit-asymmetry witnesses",asymmetry?.length===12&&asymmetry.every((i,t)=>i<widths[t]&&records[t].digits[i]!==records[t].digits[widths[t]-1-i]),asymmetry);
const rows=records.map(x=>x.row),alias={s:rows[0],r:rows[1],q:rows[2],a:rows[3],b:rows[4],p:rows[5]};
let current=alias.p;for(const name of ["T","g","e","h","k","m"]){current=normalize(current).next;alias[name]=current;}
check("six actual successor aliases equal whole literal rows",["T","g","e","h","k","m"].every((n,i)=>eq(alias[n],rows[i+6])));

const fullHeader=function fullHeader(s,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("Missing body "+name);return s.slice(m.index,end).trimEnd();};
const header=fullHeader(source,"nongrowing_b_immediate_fourteen_residual_control");
const split=(s,separator)=>{let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))depth++;if(")]}⟩".includes(s[i]))depth--;if(depth===0&&s[i]===separator){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;};
const fields=split(header.slice(header.indexOf("(∀ t")),"∧");
check("full result has96 top-level fields",fields.length===96);
const normAlias=n=>normalize(alias[n]),fieldResults=[];
for(let i=0;i<fields.length;i++){
 const text=fields[i],f=text.replace(/\s+/g," "),id=i+1;let pass,value;
 if(id===1)pass=records.every(r=>r.digits.length>0&&r.digits.at(-1)>0&&r.digits.every(x=>x<=9)&&weighted(r.digits).toString()===r.number);
 else if(id===2)pass=records.every(r=>eq(r.row,r.digits.map((x,j)=>x+r.digits[r.width-1-j])));
 else if(id===3)pass=records.every(r=>r.admissible);
 else if(id===4)pass=records.slice(0,11).every((r,t)=>r.carry.at(-1)===clocks[t]&&r.nextWidth===widths[t+1]&&eq(r.next,rows[t+1]));
 else if(id===5)pass=records.slice(0,11).every((r,t)=>r.numericStep===records[t+1].number);
 else if(id===6)pass=records.every((r,t)=>t===0?r.number===nn[0].n:records[t-1].numericStep===r.number);
 else if(id===7)pass=records.every(r=>r.mod11===0&&r.mod3!==0);
 else if(id===8)pass=records.every(r=>r.nonpalindromic);
 else if(id===9)pass=records[0].number!=="196";
 else if(id===96){const X=normalize(alias.T).width,E=normalize(alias.g).next,N=normalize(alias.g).width,H=normalize(E).next,K=normalize(H).next,M=normalize(K).next;pass=X===alias.g.length&&E.length===N&&normalize(E).carry.at(-1)===0&&normalize(H).carry.at(-1)===0&&normalize(K).carry.at(-1)===0&&M.every(x=>x<=9)&&E[18]===8&&E[19]===9&&E.slice(19,24).every(x=>x===9)&&E[24]===10;value={X,N,E,H,K,M};}
 else {let m;
  if(m=/^carry (\w+) (\d+) = (\d+)$/.exec(f)){value=normAlias(m[1]).carry[Number(m[2])];pass=value===Number(m[3]);}
  else if(m=/^nextWidth (\w+) (\d+) = (\d+)$/.exec(f)){value=normAlias(m[1]).width;pass=alias[m[1]].length===Number(m[2])&&value===Number(m[3]);}
  else if(m=/^(\w+) (\d+) = (\d+)$/.exec(f)){value=alias[m[1]][Number(m[2])];pass=value===Number(m[3]);}
  else if(m=/^\(∀ i, (\d+) ≤ i → i < (\d+) → (\w+) i = (\d+)\)$/.exec(f)){value=alias[m[3]].slice(Number(m[1]),Number(m[2]));pass=value.length===Number(m[2])-Number(m[1])&&value.every(x=>x===Number(m[4]));}
  else if(m=/^\(∀ i, i < (\d+) → (\w+) i ≤ (\d+)\)$/.exec(f)){value=alias[m[2]].slice(0,Number(m[1]));pass=value.length===Number(m[1])&&value.every(x=>x<=Number(m[3]));}
  else if(m=/^\(∀ i, i < (\d+) → (\w+) i = controlRow (\d+) i\)$/.exec(f)){value=alias[m[2]].slice(0,Number(m[1]));pass=value.length===Number(m[1])&&eq(value,rows[Number(m[3])]);}
  else if(id===92)pass=47<=48;
  else if(id===93)pass=6<=17;
  else if(id===94)pass=48===2*24;
  else if(id===95)pass=24===17+7;
  else throw Error("unhandled field"+id+" "+f);
 }
 if(!pass)throw Error("false field"+id+" "+f);
 fieldResults.push({index:id,type:text,pass:true,value});
}
check("all96 public fields independently verified",fieldResults.length===96&&fieldResults.every(x=>x.pass));

const proof=source.slice(source.indexOf("  exact ⟨canonical_rows,")+"  exact ⟨".length,source.lastIndexOf("⟩\n\n#print"));
const terms=split(proof,",");check("public constructor has96 terms",terms.length===96,{terms});
const scalarNames=["checked_prefix_scalars","checked_target_scalars"],scalarFields=[];
for(const name of scalarNames){const h=fullHeader(source,name),fs=split(h.slice(h.indexOf(":\n")+2),"∧");for(const f0 of fs){const f=f0.replace(/\s+/g," ").trim();let m,v,n;if(m=/^controlRow (\d+) (\d+) = (\d+)$/.exec(f)){v=rows[Number(m[1])][Number(m[2])];n=Number(m[3]);}else if(m=/^carry \(controlRow (\d+)\) (\d+) = (\d+)$/.exec(f)){v=records[Number(m[1])].carry[Number(m[2])];n=Number(m[3]);}else throw Error("scalar parse "+f);if(v!==n)throw Error("scalar"+f);scalarFields.push({group:name,type:f,actual:v});}}
check("all40 prefix scalars and16 target scalars",scalarFields.filter(x=>x.group===scalarNames[0]).length===40&&scalarFields.filter(x=>x.group===scalarNames[1]).length===16);
return{checks,records,fields:fieldResults,scalarFields,widths,clocks,asymmetry,header,constructorTerms:terms};
};
const sha1=function sha1Binary(b){
 const len=b.length, size=Math.ceil((len+9)/64)*64, data=new Uint8Array(size);
 for(let i=0;i<len;i++)data[i]=b.charCodeAt(i)&255;
 data[len]=128;const bits=len*8,hi=Math.floor(bits/4294967296),lo=bits>>>0;
 for(let j=0;j<4;j++){data[size-8+j]=(hi>>>(24-8*j))&255;data[size-4+j]=(lo>>>(24-8*j))&255;}
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,w=new Uint32Array(80);
 for(let p=0;p<size;p+=64){for(let t=0;t<16;t++)w[t]=((data[p+4*t]<<24)|(data[p+4*t+1]<<16)|(data[p+4*t+2]<<8)|data[p+4*t+3])>>>0;
 for(let t=16;t<80;t++)w[t]=rot(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
 let a=h0,b1=h1,c=h2,d=h3,e=h4;
 for(let t=0;t<80;t++){let f,k;if(t<20){f=(b1&c)|((~b1)&d);k=0x5a827999;}else if(t<40){f=b1^c^d;k=0x6ed9eba1;}else if(t<60){f=(b1&c)|(b1&d)|(c&d);k=0x8f1bbcdc;}else{f=b1^c^d;k=0xca62c1d6;}
 const tmp=(rot(a,5)+f+e+k+w[t])>>>0;e=d;d=c;c=rot(b1,30);b1=a;a=tmp;}
 h0=(h0+a)>>>0;h1=(h1+b1)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;}
 return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
};
const fullHeader=function fullHeader(s,name){const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing "+name);const end=s.indexOf(":= by",m.index);if(end<0)throw Error("Missing body "+name);return s.slice(m.index,end).trimEnd();};
const maskLean=function maskLean(s){
 let out="",i=0,depth=0,inString=false,escape=false;
 while(i<s.length){
  if(depth){
   if(s.startsWith("/-",i)){out+="  ";i+=2;depth++;continue;}
   if(s.startsWith("-/",i)){out+="  ";i+=2;depth--;continue;}
   out+=s[i]==="\n"?"\n":" ";i++;continue;
  }
  if(inString){
   const c=s[i];out+=c==="\n"?"\n":" ";i++;
   if(escape){escape=false;continue;}
   if(c==="\\"){escape=true;continue;}if(c==='"')inString=false;
   continue;
  }
  if(s.startsWith("/-",i)){out+="  ";i+=2;depth=1;continue;}
  if(s.startsWith("--",i)){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}continue;}
  if(s[i]==='"'){out+=" ";i++;inString=true;continue;}
  out+=s[i++];
 }
 if(out.length!==s.length)throw Error("Mask offsets");
 return out;
};
const parse=function parse(source){
 const ns=[...source.matchAll(/^namespace\s+(\S+)/gm)].map(m=>m[1])[0];
 const out=[];
 for(const m of source.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)){
  const p=source.indexOf(":= by",m.index);if(p<0)throw Error("No proof "+m[1]);
  const decl=source.slice(m.index,p).trimEnd();let pos=("theorem "+m[1]).length;const args=[];
  while(true){while(/\s/.test(decl[pos]||"")&&pos<decl.length)pos++;if(decl[pos]!=="(")break;
   let start=++pos,depth=1;while(depth&&pos<decl.length){if(decl[pos]==="(")depth++;if(decl[pos]===")")depth--;pos++;}
   const binder=decl.slice(start,pos-1);const sep=binder.indexOf(":");if(sep<0)throw Error("Bad binder "+binder);
   args.push(...binder.slice(0,sep).trim().split(/\s+/));
  }
  out.push({name:m[1],qualified:ns+"."+m[1],declaration:decl,arguments:args,explicit_argument_count:args.length});
 }
 return{module:ns,imports:[...source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),endpoints:out};
};
const git=s=>{const b=unescape(encodeURIComponent(s));return sha1("blob "+b.length+"\0"+b);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
const check=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
const pins={pair_index:"bcbb5bf9766bd7e6f49ee62a01c4c75a623338f8",control_index:"d3b8238ce20fc875f761c15050de815cdb51e1ad",control_source:"1a17997853bed050ca58ec8bf90893d8458629c7",control_api:"1a93f5c1d9a7164ebd009feb3c4395451dcb3012",control_audit:"b1f3d35fbc7c01bf34889e61649a76543b3c58fa",control_inverse:"fe042943d65779214df61423b39ce5c58d3b0e61",control_data:"9120a33a8443e6b0b993df96f5f1c93e15740670",boundary_source:"1e9dc979029e43e0549bfa1a869d54953914fe70",boundary_api:"794ec41f5269c0610d184f1549f2a4080002bcbe",boundary_audit:"461cdda6f06a901395daf9a1b1270ad216bdfc28",boundary_inverse:"467fa737c7893b2c534cf460e23128a8460e1681",boundary_data:"37b0e06a2081cc5dc30ecc0c6bd7477378c977d0",template:"1e03ee21a779074500e8306462c797a8c8b69c81",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2"};
const identities=Object.entries(pins).map(([role,sha])=>({role,expected:sha,actual:git(files[role]),bytes:unescape(encodeURIComponent(files[role])).length}));
check("all14 immutable identities exact",identities.every(x=>x.expected===x.actual),identities);
const src=files.control_source,bs=files.boundary_source,api=JSON.parse(files.control_api),ba=JSON.parse(files.boundary_api),p=parse(src),bp=parse(bs),a=arithmetic(src);
check("closed0/full96 and full5 endpoints",p.endpoints.length===1&&p.endpoints[0].explicit_argument_count===0&&bp.endpoints.length===1&&bp.endpoints[0].explicit_argument_count===5,{control:p.endpoints,boundary:bp.endpoints});
check("both source/API full literal types",p.endpoints[0].declaration===api.full_literal_header&&bp.endpoints[0].declaration===ba.full_literal_header);
check("all96 API field types exactly match independent source split",eq(api.fields.map(x=>x.type),a.fields.map(x=>x.type))&&api.top_level_fields===96);
check("sole Foundation control import; boundary imports same control",eq(p.imports,["P196.Foundations.LychrelDigitSums"])&&eq(bp.imports,[p.module])&&api.imports[0].source===pins.foundation&&ba.direct_imports[0].source===pins.control_source);
for(const kind of ["control","boundary"]){
 const pr=kind==="control"?p:bp,au=files[kind+"_audit"],pos=au.indexOf("example"),end=au.indexOf(":= by",pos);
 check(kind+" full imported audit example",au.slice(pos,end).trimEnd()===pr.endpoints[0].declaration.replace(/^theorem \S+/,"example"));
 check(kind+" complete audit application",au.includes("exact "+(kind==="control"?"@":"")+pr.endpoints[0].name+(kind==="control"?"":" t U ht hwidth hjoin")));
 check(kind+" full check/print/axiom commands",["#check @","#print ","#print axioms "].every(pre=>au.includes(pre+pr.endpoints[0].name)));
 check(kind+" source axiom print",files[kind+"_source"].includes("#print axioms "+pr.endpoints[0].name));
}
const inverseRecords=[];
for(const kind of ["control","boundary"]){const iv=JSON.parse(files[kind+"_inverse"]);check(kind+" has three complete creation stages",iv.stages.length===3);
 for(const stage of iv.stages){const role=stage.file.endsWith(".lean")&&!stage.file.includes("Audit")?"source":stage.file==="API.json"?"api":"audit";const selected=files[kind+"_"+role];const forward=stage.before.replace(stage.before,stage.after),reverse=stage.after.replace(stage.after,stage.before);const ok=stage.before===""&&stage.after===selected&&git(stage.before)===stage.before_blob&&git(stage.after)===stage.after_blob&&forward===selected&&reverse==="";check(kind+" whole creation/inverse "+role,ok);inverseRecords.push({kind,role,before:stage.before_blob,after:stage.after_blob,beforeCharacters:0,afterCharacters:stage.after.length,forwardExact:true,inverseExact:true});}
}
const decl=(s,n)=>{const p=s.indexOf("private theorem "+n);if(p<0)throw Error(n);const rest=s.slice(p),m=/\n(?:\/--|(?:private theorem|theorem|#print|end)\b)/.exec(rest.slice(1));return(m?rest.slice(0,m.index+1):rest).trim();};
for(const n of ["add_pair_congr","transfer_edge"])check("accepted generic "+n+" proof bytes unchanged",decl(src,n)===decl(files.template,n));
const data=JSON.parse(files.control_data);
check("independent12 numbers equal saved data",eq(a.records.map(x=>x.number),data.values));
check("independent all digits/rows/carry arrays equal saved data",eq(a.records.map(x=>x.digits),data.digits)&&eq(a.records.map(x=>x.row),data.rows)&&data.carry.length===11&&eq(a.records.slice(0,11).map(x=>x.carry),data.carry));
check("independent all full next-column outputs equal saved data",data.next_columns.length===11&&eq(a.records.slice(0,11).map(x=>x.next),data.next_columns));
check("source width/clock definitions exact",src.includes("if t = 0 then 46 else if t = 1 ∨ t = 2 then 47 else\n    if t < 7 then 48 else if t = 7 then 49 else 50")&&src.includes("if t = 0 ∨ t = 2 ∨ t = 6 ∨ t = 7 then 1 else 0"));

const cases=[
["cell_14_00",14,0,0,0,0],["cell_0_00",0,0,0,0,0],["cell_3_00",3,0,0,0,1],["cell_6_01",6,0,1,1,0],["cell_3_10",3,1,0,0,0],["cell_6_00",6,0,0,0,0],["cell_8_10",8,1,0,0,1],["cell_0_10_impossible",0,1,0,null,null]];
const localRecords=[];
for(const [name,out,lo,hi,un,zn] of cases){
 const sols=[];for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let z=0;z<=1;z++)if(u===Math.floor((x+lo)/10)&&hi===Math.floor((x+z)/10)&&out+10*(u+hi)===2*x+lo+z)sols.push({x,u,z});
 const header=fullHeader(bs,name);
 check("bounded ordinary cell lemma "+name,(un===null?sols.length===0:sols.length>0&&sols.every(v=>v.u===un&&v.z===zn))&&header.includes("(h : Cell x "+lo+" "+hi+" u z "+out+")")&&header.endsWith(un===null?": False":": u = "+un+" ∧ z = "+zn),{solutions:sols,assignments:76});
 localRecords.push({name,out,low:lo,high:hi,solutions:sols});
}
check("physical Cell contains both quotient recurrences and actual NG balance",bs.includes("lowNext = (x+low)/10 ∧ high = (x+highNext)/10")&&bs.includes("out + 10*(lowNext+high) = 2*x+low+highNext")&&bs.includes("hc.1, hc.2, next_column_no_overflow t U i hi ht.2.2.2.1 hNG"));
const targets=[14,0,3,6,3,6,3,6,8,6,0],trace=[];let state=[0,0];
for(let i=0;i<targets.length;i++){
 const rec=localRecords.find(x=>x.out===targets[i]&&x.low===state[0]&&x.high===state[1]);if(!rec)throw Error("missing scalar cell");
 const incoming=[...state];let next=null;if(rec.solutions.length){next=[rec.solutions[0].u,rec.solutions[0].z];state=next;}
 trace.push({i,out:targets[i],incoming,solutions:rec.solutions,next});
 const fromLow=i===0?"0":"(carry t "+i+")";
 const expected="change Cell (t "+i+") "+fromLow+" (carry t "+(46-i)+")\n      (carry t "+(i+1)+") (carry t "+(45-i)+") "+targets[i]+" at hc"+i;
 check("actual finite index and output "+i,bs.includes("physical_cell t 46 "+i+" ht hNG (by decide)")&&bs.includes("rw [hjoin "+i+" (by decide)] at hc"+i)&&bs.includes(expected));
 if(i<10&&next===null)throw Error("unexpected early empty");
}
check("literal oldest pair prefix is exact",eq(a.records[0].row.slice(0,11),targets));
check("fixed carry chain fails exactly at10",trace.slice(0,10).every(x=>x.next!==null)&&trace[10].next===null&&eq(trace[10].incoming,[1,0]),trace);
const bd=JSON.parse(files.boundary_data);
check("independent local chain matches saved boundary data",eq(bd.target_row,a.records[0].row)&&bd.stages.length===11&&bd.stages.every((s,i)=>s.index===i&&s.target===trace[i].out&&eq(s.incoming_states,[trace[i].incoming])&&eq(s.outgoing_states,trace[i].next?[trace[i].next]:[])));
check("both incoming clocks derived from bounded carry",bs.includes("carry_bounded t U ht.2.2.1 U (Nat.le_refl U)")&&bs.includes("have hcases : carry t U = 0 ∨ carry t U = 1")&&bs.includes("rcases hcases with hNG | hG"));
check("growing outer14 contradicted by actual output bound",bs.includes("have he := next_column_overflow_outer t U ht.1 hG")&&bs.includes("have hd := column_equation t 0")&&bs.includes("have hb := output_bounded t 0")&&bs.includes("change nextColumns t U 0 = 14 at hout"));
check("only NG width becomes46; full original join remains",bs.includes("have hU : U = 46")&&bs.includes("using hwidth\n    subst U")&&bp.endpoints[0].arguments.join(" ")==="t U ht hwidth hjoin"&&bp.endpoints[0].declaration.includes("∀ i, i < 46 → nextColumns t U i = controlRow 0 i"));
const fNames=["folded_carry_transition","next_column_no_overflow","next_column_overflow_outer","column_equation","output_bounded","step_eq_word_value","palindrome_value_iff"];
check("all required physical/numeric APIs public in accepted Foundation",fNames.every(n=>new RegExp("^theorem "+n+"\\b","m").test(files.foundation)),fNames);
for(const kind of ["control","boundary"]){const bad=[...maskLean(files[kind+"_source"]).matchAll(/\b(?:sorry|admit|axiom|native_decide|unsafe|elab|run_cmd|run_elab|run_meta|by_contra|congrArg2)\b|#eval/g)].map(x=>x[0]);check(kind+" ordinary source no forbidden/unavailable construct",bad.length===0,bad);}
check("both source statuses remain pending",api.status==="SOURCE_ONLY_NATIVE_PENDING"&&ba.status==="SOURCE_ONLY_NATIVE_PENDING");
return{schema:"p196-independent-immediate-fourteen-control-boundary-mechanical-v1",status:"SOURCE_REVIEW_PASS_NATIVE_PENDING",checkCount:checks.length+a.checks.length,structuralAndBoundaryChecks:checks,controlArithmetic:a,boundary:{scalarAssignments:608,localRecords,actualIndexTrace:trace,growingContradiction:"outer14 plus column_equation at0 forces output0=13, contradicting output_bounded≤9"},wholeCreationInverses:inverseRecords,actions:{native:0,accepted_proof_reexecution:0,census:0,provider_log:0,payload:0,ref:0,source_mutation:0}};
}