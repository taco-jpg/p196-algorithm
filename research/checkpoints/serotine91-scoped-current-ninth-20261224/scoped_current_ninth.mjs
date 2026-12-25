// Reproduce the bounded ninth-coordinate lift; never calls an inverse/orbit producer.
import fs from "node:fs";
const compute=function(inputs,packed){
  let incomingEvaluations=0,futureEvaluations=0;
  function forward(s,e){
    let loCarry=0;const low=s.map(a=>{const d=(a+loCarry)%10;loCarry=Math.floor((a+loCarry)/10);return d;});
    let hiCarry=e;const high=Array(s.length);
    for(let i=s.length-1;i>=0;i--){high[i]=(s[i]+hiCarry)%10;hiCarry=Math.floor((s[i]+hiCarry)/10);}
    const growth=hiCarry;
    return{word:low.map((a,i)=>a+(growth===0?high[i]:(i===0?1:high[i-1]))),growth};
  }
  const edges=new Map(packed.edges.map(e=>[e.key,e.ports]));
  const families=inputs.map(f=>{
    const currentSet=new Set(f.current8.map(p=>19*p[0]+p[1]));
    const ports=edges.get(f.previous6.join(",")+"->"+f.current6.join(","));
    if(!ports)throw Error("missing frozen edge");
    const sourceCodes=[...new Set(ports.filter(p=>currentSet.has(p[1])).map(p=>p[0]))].sort((a,b)=>a-b);
    const oldTriples=new Set(ports.map(p=>p[0]+":"+p[1]+":"+p[2]));
    const incoming=new Map();
    for(const sourceCode of sourceCodes)for(let c=0;c<19;c++)for(let seam=0;seam<2;seam++){
      const source=[...f.previous6,Math.floor(sourceCode/19),sourceCode%19,c],out=forward(source,seam);incomingEvaluations++;
      if(out.word.slice(0,6).join(",")!==f.current6.join(","))continue;
      const tc=19*out.word[6]+out.word[7];if(!currentSet.has(tc))continue;
      if(!oldTriples.has(sourceCode+":"+tc+":"+out.growth))throw Error("nine lift violates saved eight projection");
      const key=out.word.join(",");if(!incoming.has(key))incoming.set(key,[]);
      incoming.get(key).push({source,seam,growth:out.growth});
    }
    const candidates=[];
    for(const p of f.current8)for(let c=0;c<19;c++){
      const current=[...f.current6,...p,c],key=current.join(",");
      let stage=new Map([[key,{word:current,seams:[],growths:[]}]]);
      const layerCounts=[1];
      for(let i=0;i<6;i++){
        const next=new Map();
        for(const v of stage.values())for(let seam=0;seam<2;seam++){
          const o=forward(v.word,seam);futureEvaluations++;
          const k=o.word.join(",");if(!next.has(k))next.set(k,{word:o.word,seams:[...v.seams,seam],growths:[...v.growths,o.growth]});
        }
        stage=next;layerCounts.push(stage.size);
      }
      const lowTerminals=[...stage.values()].filter(v=>v.word.every(a=>a<=9)),iw=incoming.get(key)??[];
      candidates.push({current,incoming_witnesses:iw,layer_counts:layerCounts,low_terminals:lowTerminals,compatible:iw.length>0&&lowTerminals.length>0});
    }
    const survivors=candidates.filter(x=>x.compatible),seven=new Map(),eight=new Map();
    for(const c of survivors){const a=c.current[6],b=c.current[7],key=a+","+b;
      if(!seven.has(a))seven.set(a,new Set());seven.get(a).add(b);
      if(!eight.has(key))eight.set(key,[]);eight.get(key).push(c.current[8]);}
    return{current6:f.current6,previous6:f.previous6,source8_codes:sourceCodes,candidates,summary:{current8_input_count:f.current8.length,candidate9_count:candidates.length,incoming9_count:candidates.filter(x=>x.incoming_witnesses.length).length,future9_count:candidates.filter(x=>x.low_terminals.length).length,compatible9_count:survivors.length,surviving_sevenths:[...seven.keys()].sort((a,b)=>a-b),surviving_current8:[...eight.entries()].map(([k,v])=>({pair:k.split(",").map(Number),ninths:v}))}};
  });
  return{schema:"p196-r91-scoped-current9-immediate-predecessor-future6-v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",incoming_evaluations:incomingEvaluations,future_evaluations:futureEvaluations,families};
};
const [inputsPath,portsPath,outputPath]=process.argv.slice(2);
if(!outputPath)throw new Error("usage: node scoped_current_ninth.mjs current8_inputs.json eighth_ports_packed.json result.json");
const result=compute(JSON.parse(fs.readFileSync(inputsPath,"utf8")),JSON.parse(fs.readFileSync(portsPath,"utf8")));
fs.writeFileSync(outputPath,JSON.stringify(result)+"\n");
