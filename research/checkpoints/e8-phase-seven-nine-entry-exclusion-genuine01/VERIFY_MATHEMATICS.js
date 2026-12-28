(function verifyHeadsEntryMathematics(I) {
 const checks=[],check=(name,ok,details={})=>checks.push({name,pass:!!ok,...details});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const D=Object.fromEntries(I.api.own_declarations.map(x=>[x.name,x])),decl=n=>D[n].text;
 const rhs=n=>decl(n).slice(decl(n).indexOf(":=")+2).trim();
 const short={high3:"(q.2.2.2+t)/10",high2:"(q.2.2.1+high3 q t)/10",high1:"(q.2.1+high2 q t)/10",high0:"(q.1+high1 q t)/10",low1:"(q.1+s)/10",low2:"(q.2.1+low1 q s)/10",low3:"(q.2.2.1+low2 q s)/10",triHigh2:"(q.2.2+t)/10",triHigh1:"(q.2.1+triHigh2 q t)/10",triHigh0:"(q.1+triHigh1 q t)/10",triLow1:"(q.1+s)/10",triLow2:"(q.2.1+triLow1 q s)/10",entrySeed:"((y+1)%10+y,2*m+(y+1)/10,18,z)",rowOf:"(A u 8,A u 9,A u 10,A u 11)",tripleOf:"(A u 8,A u 9,A u 10)",earlyGuard:"decide (u%2=0 ∨ high0 q tail=0)",lateGuard:"decide (u%2=0 ∨ triHigh0 q tail=1)",cropFifteen:"decide (high0 q tail=0 ∧ (q.1+1)%10+(q.1+high1 q tail)%10=16)",cropTwentyTwo:"decide ((q.1+1)%10+(16+triHigh0 q tail)%10=12)",coefficient:"cell (fullRow k R u) j",lowScan:"lowAt (fullRow k R u) (rightFrameAt u).lowIn j",highScan:"highAt (fullRow k R u) (rightFrameAt u).highIn j"};
 for(const [name,want] of Object.entries(short))check("exact scalar/scan definition "+name,compact(rhs(name))===compact(want));
 check("qualified early scalar retains y<=9",decl("even_six_gap_certificate").includes("y≤9 → y≤m+1")&&decl("even_six_gap").includes("(hy9 : y≤9)")&&decl("even_six_gap").includes("exact cert hy9"));
 for(let y=1;y<=9;y++){const t=compact(decl("no_entry_"+y));check("complete bounded certificate "+y,t.includes("∀m:Fin10,∀z:Fin19,")&&t.includes("m.val+("+y+"+1)/10≤9→"+y+"≤m.val+1→")&&t.includes("earlySurvives78(entrySeed"+y+"m.valz.val)=false:=bydecide"));}
 check("all nine cases feed contradiction",Array.from({length:9},(_,j)=>"exact no_entry_"+(j+1)).every(t=>decl("entry_impossible").includes(t)));
 const fs=I.providers.Frames,start=fs.indexOf("def frames : List Frame := ["),end=fs.indexOf("\n]",start);
 const frames=fs.slice(start,end).split("\n").filter(l=>l.trim().startsWith("{ lowIn")).map(l=>Object.fromEntries([...l.matchAll(/(\w+)\s*:=\s*(\[[^\]]*\]|\d+|true|false)/g)].map(m=>[m[1],JSON.parse(m[2])])));
 check("76 exact literal frames",start>=0&&end>start&&frames.length===76);
 const list=n=>JSON.parse(I.providers.Frontier.match(new RegExp("def "+n+"[^\\n]*:=\\s*(\\[[^\\]]*\\])"))[1]),E=list("eightEven"),O=list("eightOdd");
 const low=I.providers.Rotation.match(/def lowIn[\s\S]*?then\s*(\[[^\]]*\])\s*else\s*(\[[^\]]*\])/),LI=[JSON.parse(low[1]),JSON.parse(low[2])];
 check("rotation formula exact",I.providers.Rotation.includes("(10*phase t/76)%8")&&I.providers.Rotation.includes("t%304"));
 const word=u=>{const s=Math.floor(10*(u%304)/76)%8,w=u%2?O:E;return w.slice(s).concat(w.slice(0,s));},inlet=u=>LI[u%2][Math.floor(10*(u%304)/76)%8];
 const scan=(row,li,hi)=>{const l=[li],h=Array(row.length+1);h[row.length]=hi;for(let j=0;j<row.length;j++)l.push(Math.floor((row[j]+l[j])/10));for(let j=row.length-1;j>=0;j--)h[j]=Math.floor((row[j]+h[j+1])/10);return{l,h};};
 const boundaries=[];
 for(let u=6;u<=23;u++){
   const w=word(u),l=scan(w,inlet(u),0).l,crop=frames[u%76].targetLeft.length;
   boundaries.push({u,word:w,low:l,crop});
   if(u<=22)check("frozen actual boundary "+u,eq(I.finite.boundaries[u],{phase:u,word:w,low:l,crop}));
   if(u>=8&&u<=14)check("early collar "+u,crop===0&&l[8]===u%2&&(u%2===0?w[7]===0:w[7]===10&&l[7]===0&&word(u+1)[7]===0));
   if(u>=16&&u<=21)check("late collar "+u,crop===0&&l[8]===1-u%2&&(u%2===0?w[7]===16:w[7]===7&&l[7]===1&&word(u+1)[7]===16));
 }
 check("actual low68 and low78",boundaries[0].low[8]===1&&boundaries[0].crop===0&&boundaries[1].low[8]===0&&boundaries[1].crop===1);
 const b15=boundaries.find(x=>x.u===15),b22=boundaries.find(x=>x.u===22);
 check("crop15 both original bulk equations",b15.crop===1&&b15.word[7]===10&&b15.low[7]===0&&b15.low[8]===1&&word(16)[6]===0&&word(16)[7]===16);
 check("crop22 original boundary equation",b22.crop===1&&b22.word[7]===16&&b22.low[8]===1&&word(23)[7]===12);
 for(let u=6;u<=22;u++)for(let j=7;j<=11;j++){const c=frames[u].targetLeft.length;check("minimal width4 index "+u+":"+j,j>0&&j<12&&c<=j&&j-c<12&&j+1<=12,{source:j,target:j-c,minimum_length:12});}
 check("high exit permits terminal index12",decl("actual_high_bit").includes("(u j : Nat)")&&decl("actual_high_bit").includes("existingSeamHeadFrameHigh u"));
 check("early actual H12 and inlet",decl("actual_quad_step").includes("(highScan k R u 12)")&&decl("actual_quad_step").includes("(u%2) 0 (u%2)"));
 check("late actual H11 and inlet",decl("actual_triple_step").includes("(highScan k R u 11)")&&decl("actual_triple_step").includes("(u%2) 16 (1-u%2)"));
 check("crop15 actual shift",decl("crop_transport").includes("A (u+1) (j-1)")&&decl("actual_fifteen_step").includes("actual_cropped_step k R hk h hw 15"));
 check("crop22 actual even edge at j8",decl("actual_twenty_two_guard").includes("actual_cropped_step k R hk h hw 22")&&decl("actual_twenty_two_guard").includes("coefficient k R 23 7="));
 for(const n of ["actual_early_survives","actual_late_survives"]){const t=decl(n);check("correlated same-tail induction "+n,t.includes("rw [edge] at rest")&&t.includes("rw [hz] at guard rest")&&t.includes("rw [ho] at guard rest")&&t.includes("induction fuel generalizing u"));}
 check("early fuel7 reaches crop15 and late16",decl("actual_early_survives").includes("(hend : u+fuel=15)")&&decl("actual_early_survives").includes("actual_late_survives k R hk h hw 6 16"));
 check("late fuel6 reaches original even22",decl("actual_late_survives").includes("(hend : u+fuel=22)")&&decl("actual_late_survives").includes("actual_twenty_two_guard k R hk h hw"));
 const early=decl("actual_early_projection"),last=decl("returning_phase_seven_nine_eighteen_impossible");
 check("actual even6 scalar attachment",early.includes("even_six_gap (A 6 9) (A 6 10) (H 6 11) (A 7 9) (A 7 10)")&&early.includes("(actual_high_bit k R hk h 6 11) yle update9 update6"));
 check("fourth cell is arbitrary bounded z",early.includes("(coefficient k R 8 11)")&&!I.api.public_definitions.some(x=>x.type.includes("(fullRow k R 8) 11=18")));
 check("second public endpoint derives inlet pair",last.includes("existingNineEntrySevenStep k R hk h 11")&&last.includes("existingNineEntryLowBound")&&last.includes("have inlets := nine_output_zero")&&last.includes("k R hk h hw hnine inlets.1 hnext"));
 let counter=0;
 for(let v=0;v<=18;v++)for(let u=0;u<=18;u++)for(let r=0;r<=1;r++){const p=Math.trunc((u+r)/10),y=v%10+Math.trunc((v+p)/10),m=(u+Math.trunc(v/10))%10+(v+p)%10;if(y>m+1)counter++;check("qualified scalar "+v+":"+u+":"+r,y>9||y<=m+1);}
 check("18 excluded y10 counterexamples",counter===18);
 const next=(u,q,t)=>{
   const li=u<=15?u%2:1-u%2,{l,h}=scan(q,li,t);
   if(u===22)return(q[0]+1)%10+(16+h[0])%10===12?[[]]:[];
   if(u===15){if(h[0]!==0||(q[0]+1)%10+(q[0]+h[1])%10!==16)return[];}
   else if(u%2===1&&h[0]!== (u<15?0:1))return[];
   const z=q.map((a,j)=>(a+l[j])%10+(u%2?(a+h[j+1])%10:((j===0?(u<15?0:16):q[j-1])+h[j])%10));
   return[u===15?z.slice(1):z];
 };
 const key=q=>q.join(","),setKey=rows=>[...new Set(rows.map(key))].sort(),perY={},rejections={};
 check("1710 distinct frozen assignments",I.finite.entries.length===1710&&new Set(I.finite.entries.map(x=>[x.y,x.m,x.z].join(","))).size===1710);
 for(const e of I.finite.entries){
   const {y,m,z}=e,c=Math.trunc((y+1)/10),seed=[(y+1)%10+y,2*m+c,18,z],eligible=m+c<=9&&y<=m+1;
   check("seed and premise "+y+":"+m+":"+z,y>=1&&y<=9&&m>=0&&m<=9&&z>=0&&z<=18&&e.e===c&&eq(seed,e.seed)&&eligible===e.eligible);
   if(!eligible)continue;perY[y]=(perY[y]||0)+1;
   let states=[seed],all=true,rejected=null,layers=0;
   for(let u=8;u<=22;u++){
     const out=new Map();for(const q of states)for(let t=0;t<=1;t++)for(const row of next(u,q,t))out.set(key(row),row);
     const rows=[...out.values()],original=e.full.layers[layers++];
     all=all&&original&&original.phase===u+1&&eq(setKey(rows),setKey(original.rows));
     if(!rows.length){rejected=u;break;}states=rows;
   }
   if(rejected!==null)rejections[rejected]=(rejections[rejected]||0)+1;
   check("independent necessary-path rejection "+y+":"+m+":"+z,all&&rejected===e.full.rejection_edge&&layers===e.full.layers.length&&e.compact===false&&e.full.survives===false);
   if(y===9)check("y9 corner "+z,m===8&&eq(seed,[9,17,18,z])&&rejected===9);
 }
 check("1007 exact eligible seeds",Object.values(perY).reduce((a,b)=>a+b,0)===1007&&I.finite.eligible_entry_count===1007);
 check("independent rejection histogram",eq(rejections,I.finite.rejection_edges));
 check("all19 y9 fourth cells",perY[9]===19);
 check("local survivors are not physical witnesses",I.finite.local_survivor_count===78&&I.finite.qualification.includes("No Lean execution, existence"));
 return{schema:"p196.heads-nine-entry.independent-mathematics-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,eligible_per_y:perY,rejection_edges:rejections,actual_boundaries:boundaries,qualification:"Independent arithmetic and source-attachment review of the frozen scope. No Lean execution, accepted-provider reproof, runtime map construction, or existence assertion."};
})