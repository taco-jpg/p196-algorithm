function createPrefixTransducer(){
 const initial=h=>({overflow:h,low:0,high:h,delay:h===0?-1:1,started:false});
 const next=(s,x,b)=>({overflow:s.overflow,low:Math.floor((x+s.low)/10),high:b,delay:s.overflow===0?-1:(x+b)%10,started:true});
 const emit=(s,x,b)=>s.overflow===0?(x+s.low)%10+(x+b)%10:(x+s.low)%10+Math.max(s.delay,0);
 const choices=(s,y)=>{const out=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++){if(!s.started&&x===0)continue;if(Math.floor((x+b)/10)!==s.high||emit(s,x,b)!==y)continue;out.push({x,state:next(s,x,b)});}return out;};
 return {initial,next,emit,choices};
}

function compactVariableFrontierTools(factory) {
  const alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const encode = codes => codes.map(c => {
    if (!Number.isInteger(c) || c < 64 || c > 107) throw Error("INVALID_STARTED_CODE");
    return alphabet[c - 64];
  }).join("");
  const decode = word => Array.from(word, ch => {
    const n = alphabet.indexOf(ch);
    if (n < 0 || n > 43) throw Error("INVALID_COMPACT_CODE");
    return n + 64;
  });
  function extend(bits, seeds, options = {}) {
    const {width = 15 + Math.max(0,bits.length-5), output = 0, begin = 0, end = seeds.length,
      maxStates = 10000, maxChoices = 1000000} = options;
    if ((bits.length < 5 || bits.length > 9) || bits.some(x => x !== 0 && x !== 1) ||
        width < 1 || width > 20 || begin < 0 || end > seeds.length || begin > end)
      throw Error("INVALID_OPTIONS");
    const F = factory(), [w,p,q,h,k] = bits;
    const growth = [0,0,0,1,1,w,0,0,1-w,0,w,p,q,h,k,...bits.slice(5)];
    const cache = new Map(), seen = new Set(), records = [];
    const nextCodes = Array(width), inputs = Array(width);
    let choices = 0, completedParents = begin, status = "COMPLETE_BOUNDED_DIAGNOSTIC";
    function step(ch, row, y) {
      const v = alphabet.indexOf(ch), key = growth[row]+","+v+","+y;
      if (v < 0 || v > 43) throw Error("INVALID_SEED");
      if (!cache.has(key)) {
        const state = {overflow:growth[row],low:Math.floor((v%4)/2),
          high:v%2,delay:Math.floor(v/4)-1,started:true};
        cache.set(key,F.choices(state,y).map(z => {
          const s=z.state, code=4*(s.delay+1)+2*s.low+s.high;
          if(code<0||code>43||z.x<0||z.x>18)throw Error("INVALID_SUCCESSOR");
          return {input:z.x,letter:alphabet[code]};
        }));
      }
      return cache.get(key);
    }
    try {
      for(let parent=begin;parent<end;parent++) {
        const seed=seeds[parent];
        if(seed.length<width)throw Error("SHORT_SEED");
        function visit(row,y) {
          if(row===width) {
            const word=nextCodes.join("");
            if(!seen.has(word)) {
              if(records.length>=maxStates)throw Error("STATE_CAP");
              seen.add(word);
              records.push(parent.toString(36)+"|"+word+"|"+inputs.join(""));
            }
            return;
          }
          for(const z of step(seed[row],row,y)) {
            if(++choices>maxChoices)throw Error("CHOICE_CAP");
            nextCodes[row]=z.letter;inputs[row]=alphabet[z.input];
            visit(row+1,z.input);
          }
        }
        visit(0,output);completedParents=parent+1;
      }
    } catch(e) {
      if(!["STATE_CAP","CHOICE_CAP"].includes(e.message))throw e;
      status=e.message;
    }
    return {bits,width,output,begin,end,maxStates,maxChoices,status,
      completedParents,choices,records};
  }
  return {alphabet,encode,decode,extend};
}


function foldedCentreCascade(growth,stateWord,center){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let residual=center===null?[]:[center];const stages=[];
 for(let row=growth.length-1;row>=0;row--){const code=alphabet.indexOf(stateWord[row]),low=Math.floor((code%4)/2),high=code%2,delay=Math.floor(code/4)-1;let carry=low;const digits=[];for(const q of residual){const x=q+carry;digits.push(x%10);carry=Math.floor(x/10);}if(carry!==high)return{pass:false,row,inlet:low,required_exit:high,actual_exit:carry,residual,stages};
 const block=digits.concat(growth[row]?[delay]:[]);const output=block.map((x,i)=>x+block[block.length-1-i]);stages.push({row,input:residual,inlet:low,exit:carry,delay:growth[row]?delay:null,output});residual=output;
 }return{pass:true,residual,stages};
}


function countedProductStage(factory,growth,previous,output,isInitial=false){
 const F=factory(),abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",cache=new Map(),out=new Map(),letters=Array(growth.length);let choices=0;
 function step(ch,row,y){const key=(isInitial?"initial":ch)+","+row+","+y;if(cache.has(key))return cache.get(key);const code=abc.indexOf(ch),s=isInitial?F.initial(growth[row]):{overflow:growth[row],low:Math.floor((code%4)/2),high:code%2,delay:Math.floor(code/4)-1,started:true};const z=F.choices(s,y).map(z=>({x:z.x,c:abc[4*(z.state.delay+1)+2*z.state.low+z.state.high]}));cache.set(key,z);return z;}
 for(const[word,weight]of previous){function visit(row,y){if(row===growth.length){const w=letters.join("");out.set(w,(out.get(w)||0n)+BigInt(weight));return;}for(const z of step(word[row],row,y)){if(++choices>1500000)throw Error("CHOICE_CAP");letters[row]=z.c;visit(row+1,z.x);}}visit(0,output);}
 return {states:[...out].map(([w,n])=>[w,n.toString()]),path_count:[...out.values()].reduce((a,n)=>a+n,0n).toString(),choices};
}

function reproduceFourteenBinaryContinuation(){
 const factory=createPrefixTransducer,product=countedProductStage,T=compactVariableFrontierTools(factory);
 const bits=[0,0,1,1,1,0,0,0],growth=[0,0,0,1,1,0,0,0,1,0,0,0,1,1];
 const prescribed=[11,11,0,0,0,0,11,11],fixed=[],binary=[],centres=[],data={};
 let ss=[["","1"]];
 for(let i=0;i<prescribed.length;i++){
   const r=product(factory,growth,ss,prescribed[i],i===0);ss=r.states;
   data["fixed_"+(i+1)]=r;fixed.push({columns:i+1,output:prescribed[i],states:ss.length,paths:r.path_count,choices:r.choices});
 }
 let seeds=ss.map(z=>z[0]);
 for(let depth=1;depth<=6;depth++){
   const next=new Set(),outputs=[];
   for(const y of[0,11]){
     const r=T.extend(bits,seeds,{width:14,output:y,maxStates:200000,maxChoices:20000000});
     if(r.status!=="COMPLETE_BOUNDED_DIAGNOSTIC"||r.completedParents!==seeds.length)throw Error("INCOMPLETE_BINARY_STAGE");
     data["binary_"+depth+"_"+y]=r;
     for(const record of r.records)next.add(record.split("|")[1]);
     outputs.push({output:y,states:r.records.length,choices:r.choices});
   }
   binary.push({depth,parents:seeds.length,outputs,union:next.size});seeds=[...next];
 }
 if(seeds.length)throw Error("BINARY_SURVIVORS");
 for(const cut of[4,5,6,7]){
   const states=data["fixed_"+cut].states;let tested=0,closures=0;
   for(const[word]of states)for(const centre of[null,0,2,4,6,8,10,12,14,16,18]){
     tested++;if(foldedCentreCascade(growth,word,centre).pass)closures++;
   }
   centres.push({cut,states:states.length,tested,closures});
 }
 if(centres.some(r=>r.closures))throw Error("CENTRE_SURVIVOR");
 return{status:"COMPUTATIONAL_ONLY_NO_NATIVE_CLAIM",growth,prescribed,fixed,binary,centres,data,
 limitations:["Exactly gap m=4; no exclusion for m>=6 is inferred.","Centre evaluator needs a proved exact ordinary-word attachment.","Current binary coefficients require the explicit next-palindrome hypothesis.","No P196 resolution or new native acceptance is asserted."]};
}

export { reproduceFourteenBinaryContinuation };
