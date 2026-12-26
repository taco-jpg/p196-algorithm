import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const [root,outPath]=process.argv.slice(2);
const sha=s=>crypto.createHash('sha256').update(s).digest('hex');
const read=p=>fs.readFileSync(path.join(root,p),'utf8');
const frameSource=read('proof_basis/WidthFourFrames.lean.txt'),wordSource=read('proof_basis/SpatialThreeCore.lean.txt');
const block=frameSource.match(/def frames : List Frame := \[([\s\S]*?)\n\]/)?.[1];
if(!block)throw Error('exact Lean frame literal missing');
const frames=[...block.matchAll(/\{([^{}]+)\}/g)].map(m=>{
  const f={};for(const x of m[1].matchAll(/([A-Za-z][A-Za-z0-9]*)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g)){
    const z=x[2];f[x[1]]=z.startsWith('[')?JSON.parse(z):z==='true'?true:z==='false'?false:Number(z);
  }return f;
});
const wordBlock=wordSource.match(/def phaseWords : List \(List Nat\) := (\[[\s\S]*?\n\])/);
if(!wordBlock)throw Error('exact Lean bulk literal missing');
const words=JSON.parse(wordBlock[1]);
if(frames.length!==76||words.length!==114)throw Error('table sizes');
if(JSON.stringify(frames)!==JSON.stringify(JSON.parse(read('frames.json'))))throw Error('frame table mismatch');
if(JSON.stringify(words)!==JSON.stringify(JSON.parse(read('phase_words.json'))))throw Error('bulk table mismatch');
function word(t,c){return [0,1,2].map(i=>words[t%114][(c+i)%3]);}
const originalPins=['81ad83b369ba63cdb95c68aec37b84d137f728e30896c801088fcecab1d105ed','76ba5d59671b6cec1ede38bf374fb7387f2d297efb4910e0010890eb17eb1af1','f9e5e86be349b04e2a469df03e105acb1b3fa1f2246abfb6c35c99b7af73da62'];
const records=[];
for(let cut=0;cut<3;cut++){
  const rows=[];
  for(let t=0;t<228;t++){
    const base=frames[t%76],w=word(t,cut),v=word(t+1,cut);
    const highA=(w[2]+Math.floor(w[0]/10))%10;
    const f={...base,lowIn:Math.floor(w[2]/10),
      highLeft0:Array(base.highLeft0.length).fill(highA),
      highLeft1:Array(base.highLeft0.length).fill(highA),
      prefix0:true,prefix1:true,targetLeft:Array(base.targetLeft.length).fill(v[2])};
    const row=[f.lowIn,f.highIn,f.highLeft0.length,f.highRight0.length,f.targetLeft.length,f.targetRight.length];
    for(const k of ['prefix','suffix','lowHead','highLeft','highRight'])for(const e of [0,1]){
      const z=f[k+e];row.push(Array.isArray(z)?(z[0]??0):Number(z));
    }
    row.push(f.targetLeft[0]??0,f.targetRight[0]??0,...w,...v);
    if(row.length!==24)throw Error('flat frame arity');
    rows.push(row.join(' '));
  }
  const flat=rows.join('\n')+'\n',actual=read('R9_cut'+cut+'.frames.txt');
  if(flat!==actual||sha(flat)!==originalPins[cut])throw Error('original RIGHT flat-frame pin mismatch');
  records.push({cut,rows:228,bytes:Buffer.byteLength(flat),sha256:sha(flat),prior_original_RIGHT_pin:originalPins[cut]});
}
fs.writeFileSync(outPath,JSON.stringify({status:'PASS_EXACT_RETAINED_LEAN_AND_ORIGINAL_RIGHT_FRAME_PINS',
  frame_lean_sha256:sha(frameSource),bulk_lean_sha256:sha(wordSource),records,
  root_queries_executed:0,new_finite_certificates:0},null,2)+'\n',{flag:'wx'});
