function(source, report) {
 const checks=[];
 const add=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};
 const decl=(name,next)=>source.slice(source.indexOf("def "+name+" "),source.indexOf("\ndef "+next+" "));
 const list=(text)=>JSON.parse(text.slice(text.indexOf(":=")+2).trim().replace(/\((\d+),\s*(\d+)\)/g,"[$1,$2]"));
 const states=list(decl("summaryStates","summaryTransitions"));
 const transitions=list(decl("summaryTransitions","projectionTable"));
 const ptext=source.slice(source.indexOf("def projectionTable "),source.indexOf("\ndef forwardT "));
 const projection=list(ptext);
 const fixed=report.factor.complete_table,quot=fixed.quotient;
 add("states/literal",JSON.stringify(states)===JSON.stringify(fixed.states));
 add("transitions/literal",JSON.stringify(transitions)===JSON.stringify(fixed.table));
 add("projection/literal",JSON.stringify(projection)===JSON.stringify(quot.projection));
 const code=(n,c)=>{const a=c?Math.floor(n/4):n;return [a%2,Math.floor(a/2)%2];};
 const compose=(f,g,c)=>{const a=f(c),b=g(a[0]);return [b[0],a[1]^b[1]];};
 const letterClass=a=>a<9?0:a===9?1:2;
 const letter=a=>c=>code([0,12,15][letterClass(a)],c);
 const run=(xs,c)=>{let parity=0;for(const a of xs){const r=letter(a)(c);c=r[0];parity^=r[1];}return [c,parity];};
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(let f=0;f<16;f++)for(let g=0;g<16;g++)for(let h=0;h<16;h++)for(let c=0;c<2;c++)
  add("compose_assoc/"+f+"/"+g+"/"+h+"/"+c,equal(compose(x=>compose(y=>code(f,y),y=>code(g,y),x),x=>code(h,x),c),compose(x=>code(f,x),x=>compose(y=>code(g,y),y=>code(h,y),x),c)));
 for(let a=0;a<=18;a++)for(let c=0;c<=1;c++)
  add("letter/"+a+"/"+c,equal(letter(a)(c),[Math.floor((a+c)/10),Math.floor((a+c)/10)]));
 for(let s=0;s<66;s++)for(let k=0;k<3;k++){
  const t=transitions[s][k];
  add("projection/"+s+"/"+k,projection[t]===quot.table[projection[s]][k]);
  for(let c=0;c<2;c++){
   add("forward/"+s+"/"+k+"/"+c,equal(code(states[t][0],c),compose(x=>code(states[s][0],x),x=>code([0,12,15][k],x),c)));
   add("reverse/"+s+"/"+k+"/"+c,equal(code(states[t][1],c),compose(x=>code([0,12,15][k],x),x=>code(states[s][1],x),c)));
  }
  add("finish_quotient/"+s+"/"+k,fixed.finish[s][k]===quot.finish[projection[s]][k]);
 }
 for(let s=0;s<66;s++)for(let slot=0;slot<11;slot++){
  const center=slot===0?[]:[2*(slot-1)];
  const cclass=slot===0?0:slot<6?1:2;
  const f=code(states[s][0],0),mid=run(center,f[0]),rev=code(states[s][1],mid[0]);
  add("center_finish/"+s+"/"+slot,(f[1]^mid[1]^rev[1])===quot.finish[projection[s]][cclass]);
 }
 for(const d of report.diagnostics){
  const pair=[...d.word.slice(0,-1)].map(c=>c.charCodeAt(0)-97);
  const slot=d.word.charCodeAt(d.word.length-1)-65;
  const coeff=pair.concat(slot===0?[]:[2*(slot-1)],[...pair].reverse());
  let c=0,total=0;for(const a of coeff){c=Math.floor((a+c)/10);total+=c;}
  let state=0;for(const a of pair)state=quot.table[state][letterClass(a)];
  const finish=quot.finish[state][slot===0?0:slot<6?1:2];
  add("saved_word/"+d.word,total===d.totalCarries&&total%2===d.carryParity&&finish===total%2&&state===d.state);
 }
 return {checks,summary:{count:checks.length,failed:checks.filter(x=>!x.pass).length,states:66,quotient_states:8,new_states:0,new_words:0,saved_words:report.diagnostics.length}};
}
