// Retained-edge propagation only: this program never calls the exploratory transition generator.
import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";
import { fileURLToPath } from "node:url";

export function analyseSavedMaskedCentres(data, options = {}) {
  const started = Date.now(), deadlineMs = options.deadlineMs || 20000;
  const assert = (p, s) => { if (!p) throw new Error(s); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const growth = [1,1,0,0,0,0,1,0,1,0];
  const tracked = [[3,1],[5,2],[7,4]];
  const initial = {states:growth.map(g=>[0,g,g?1:0]),route:1};
  const canon = x => JSON.stringify(x);
  const coefficientsMask = cs => tracked.reduce((v,[r,b])=>v | (cs[r]>=10?b:0),0);
  const routeTargets = (rho,a) => {
    const xs=[];
    if ((rho===1 || rho===3) && a===9) xs.push(rho);
    if (a===((rho===1 || rho===2)?14:4)) xs.push((rho+1)%4);
    return xs;
  };
  assert(same(data.growth,growth),"Wrong growth sequence");
  assert(!data.limited && data.stages.every(s=>s.complete),"Incomplete retained DAG");
  assert(data.fixed.length===11,"Wrong prefix count");
  const allStates = [[initial]];
  const masks = [[new Set([0])]], predecessors = [[new Map()]];
  const savedEdges = [], maskedStages = [], centreStages = [];
  const representatives = [], fullWitnesses = [];
  const overallMaskCounts=Array(8).fill(0);
  let validated=0, edgesChecked=0;
  function checkEdge(from,to,cs,column) {
    assert(cs.length===11 && cs.every(x=>Number.isInteger(x)&&0<=x&&x<=18),"Coefficient bounds");
    assert(from.states.length===10&&to.states.length===10,"Port dimension");
    for (let j=0;j<11;j++) if(column<data.fixed[j].length)
      assert(cs[j]===data.fixed[j][column],"Fixed prefix mismatch");
    assert(cs[10]===0||cs[10]===11,"D binary mismatch");
    for(let j=0;j<10;j++) {
      const [lo,hi,de]=from.states[j], [nl,nh,nd]=to.states[j], x=cs[j];
      assert([lo,hi,nl,nh].every(v=>v===0||v===1),"Nonbinary carry");
      assert(column!==0 || x>0,"Original started condition");
      assert(Math.floor((x+nh)/10)===hi,"Original high quotient");
      assert(nl===Math.floor((x+lo)/10),"Original low quotient");
      assert(nd===(growth[j]?(x+nh)%10:0),"Original delayed digit");
      assert(cs[j+1]===(x+lo)%10+(growth[j]?de:(x+nh)%10),"Uncoupled emission");
    }
    const active=2<=column && column<data.m+3;
    assert(active?routeTargets(from.route,cs[5]).includes(to.route):from.route===to.route,"Original Route edge");
  }
  function completeMiddle(state, centreDigit) {
    let middle=centreDigit===null?[]:[2*centreDigit];
    const centres=[middle.slice()], outputDigits=[];
    let mask=0;
    for(let j=0;j<10;j++) {
      const bit=tracked.find(([r])=>r===j);
      if(bit && middle.some(x=>x>=10)) mask|=bit[1];
      const [lo,hi,delay]=state.states[j];
      let carry=lo;
      const digits=[];
      for(const x of middle) {
        assert(Number.isInteger(x)&&0<=x&&x<=18,"Middle coefficient bound");
        digits.push((x+carry)%10); carry=Math.floor((x+carry)/10);
      }
      if(carry!==hi) return {ok:false,failed_layer:j};
      if(growth[j]) {
        assert(0<=delay&&delay<=9,"Overflow delay bound");
        digits.push(delay);
      }
      outputDigits.push(digits);
      middle=digits.map((x,i)=>x+digits[digits.length-1-i]);
      centres.push(middle);
    }
    if(!middle.every(x=>x===0||x===11)) return {ok:false,failed_layer:10};
    return {ok:true,mask,centres,outputDigits};
  }
  function pathAt(k, idx, mask) {
    const reverse=[];
    for(let level=k;level>0;level--) {
      const p=predecessors[level][idx].get(mask);
      assert(p!==undefined,"Missing witness predecessor");
      reverse.push(p.edge); idx=p.from; mask=p.mask;
    }
    assert(idx===0&&mask===0,"Wrong witness initial state");
    return reverse.reverse();
  }
  const reverseNumber = n => BigInt(n.toString().split("").reverse().join(""));
  const digits = n => n.toString().split("").reverse().map(Number);
  const paired = n => { const ds=digits(n);return ds.map((x,i)=>x+ds[ds.length-1-i]); };
  function validateWitness(k, idx, prefixMask, centreDigit, closure) {
    const path=pathAt(k,idx,prefixMask), half=Array.from({length:11},()=>[]);
    for(let c=0;c<k;c++) {
      const edge=savedEdges[c][path[c]];
      for(let r=0;r<11;r++)half[r].push(edge.coefficients[r]);
    }
    const words=half.map((h,r)=>h.concat(closure.centres[r],h.slice().reverse()));
    const q=words[0], L=q.length, ds=Array(L).fill(0);
    for(let i=0;i<Math.floor(L/2);i++) {
      ds[i]=Math.max(0,q[i]-9); ds[L-1-i]=q[i]-ds[i];
    }
    if(L%2) {assert(q[Math.floor(L/2)]%2===0,"Odd centre parity"); ds[Math.floor(L/2)]=q[Math.floor(L/2)]/2;}
    assert(ds[L-1]>0&&ds.every(x=>0<=x&&x<=9),"Canonical witness digits");
    let n=BigInt(ds.slice().reverse().join(""));
    const nums=[n], actualWidths=[n.toString().length], pals=[n===reverseNumber(n)];
    for(let r=0;r<11;r++) {
      assert(same(paired(n),words[r]),"Full paired-word validation failed at row "+r);
      if(r<10) {
        const next=n+reverseNumber(n);
        assert(next.toString().length===n.toString().length+growth[r],"Growth validation failed");
        n=next; nums.push(n);actualWidths.push(n.toString().length);pals.push(n===reverseNumber(n));
      }
    }
    const next=n+reverseNumber(n);
    nums.push(next);actualWidths.push(next.toString().length);pals.push(next===reverseNumber(next));
    assert(pals[11],"D successor is not a palindrome");
    const finalMask=prefixMask|closure.mask;
    for(const [source,bit] of tracked) {
      const hasHigh=words[source].some(x=>x>=10);
      assert(hasHigh===!!(finalMask&bit),"Mask witness disagreement");
      assert(pals[source+1]===!hasHigh,"Existing nongrowth palindrome criterion failed");
    }
    if(finalMask===7)assert(!pals.slice(0,11).some(Boolean),"Full mask did not remove earlier palindrome");
    validated++;
    return {stage:k,state_index:idx,prefix_mask:prefixMask,centre_mask:closure.mask,final_mask:finalMask,
      parity:centreDigit===null?"even":"odd",centre_digit:centreDigit,R_width:L,D_width:words[10].length,
      centres:closure.centres,edge_indices:path,numbers:nums.map(String),widths:actualWidths,
      palindromes:pals,first_palindrome:pals.findIndex(Boolean),
      residues_mod3:nums.map(x=>Number(x%3n)),residues_mod9:nums.map(x=>Number(x%9n)),
      residues_mod11:nums.map(x=>Number(x%11n)),residues_mod99:nums.map(x=>Number(x%99n))};
  }
  for(let s=0;s<data.stages.length;s++) {
    assert(Date.now()-started<deadlineMs,"Analysis deadline reached");
    const stage=data.stages[s], k=s+1, prev=allStates[s];
    assert(stage.width===k,"Layer order");
    const fromIndex=new Map(prev.map((n,i)=>[canon(n),i]));
    const toIndex=new Map(stage.states.map((n,i)=>[canon(n),i]));
    assert(toIndex.size===stage.states.length,"Duplicate retained node");
    const nextMasks=stage.states.map(()=>new Set()), nextPred=stage.states.map(()=>new Map());
    const maskEdges=[];
    for(let ei=0;ei<stage.edges.length;ei++) {
      const edge=stage.edges[ei], fi=fromIndex.get(edge.from), ti=toIndex.get(edge.to);
      assert(fi!==undefined&&ti!==undefined,"Saved edge boundary missing");
      checkEdge(prev[fi],stage.states[ti],edge.coefficients,s);edgesChecked++;
      const bits=coefficientsMask(edge.coefficients);
      for(const before of masks[s][fi]) {
        const after=before|bits;
        nextMasks[ti].add(after); maskEdges.push([ei,before,after]);
        if(!nextPred[ti].has(after))nextPred[ti].set(after,{from:fi,mask:before,edge:ei});
      }
    }
    assert(nextMasks.every(x=>x.size>0),"Retained state unreachable under exact mask propagation");
    allStates.push(stage.states);masks.push(nextMasks);predecessors.push(nextPred);savedEdges.push(stage.edges);
    const maskHistogram=Array(8).fill(0);
    for(const ms of nextMasks)for(const b of ms)maskHistogram[b]++;
    const predRecords=[];
    nextPred.forEach((pm,idx)=>{for(const [mask,p]of pm)predRecords.push([idx,mask,p.from,p.mask,p.edge]);});
    maskedStages.push({width:k,state_count:stage.states.length,state_masks:nextMasks.map(x=>[...x].sort((a,b)=>a-b)),
      mask_histogram:maskHistogram,masked_edge_count:maskEdges.length,masked_edges:maskEdges,witness_predecessors:predRecords});
    if(k<data.m+5)continue;
    const stat={width:k,source_widths:[2*k,2*k+1],D_widths:[2*k+4,2*k+5],
      candidate_centres:stage.states.length*11,physical_centre_count:0,
      mask_histogram:Array(8).fill(0),mask_histogram_by_parity:{even:Array(8).fill(0),odd:Array(8).fill(0)},
      failed_layer_histogram:Array(11).fill(0),completions:[]};
    const represented=new Set();
    for(let idx=0;idx<stage.states.length;idx++)for(const cd of [null,0,1,2,3,4,5,6,7,8,9]) {
      const closure=completeMiddle(stage.states[idx],cd);
      if(!closure.ok){stat.failed_layer_histogram[closure.failed_layer]++;continue;}
      stat.physical_centre_count++;
      const joinedMasks=[...new Set([...nextMasks[idx]].map(x=>x|closure.mask))].sort((a,b)=>a-b);
      stat.completions.push({state_index:idx,parity:cd===null?"even":"odd",centre_digit:cd,
        centre_mask:closure.mask,joined_masks:joinedMasks,centres:closure.centres});
      for(const pm of nextMasks[idx]) {
        const fm=pm|closure.mask, parity=cd===null?"even":"odd";
        stat.mask_histogram[fm]++;stat.mask_histogram_by_parity[parity][fm]++;overallMaskCounts[fm]++;
        const witness=validateWitness(k,idx,pm,cd,closure);
        if(fm===7)fullWitnesses.push(witness);
        const key=parity+":"+fm;
        if(!represented.has(key)){represented.add(key);representatives.push(witness);}
      }
    }
    centreStages.push(stat);
  }
  return {status:"COMPUTATIONAL_ONLY_PENDING_LEAN",m:data.m,b:data.b,input_depth:data.stages.length,
    inspected_centre_depths:centreStages.map(x=>x.width),growth,mask_bits:{K:1,I:2,G:4},
    masked_stages:maskedStages,centre_stages:centreStages,validated_completion_path_count:validated,
    completion_mask_histogram:overallMaskCounts,full_mask_completion_count:fullWitnesses.length,
    full_mask_witnesses:fullWitnesses,representative_witnesses:representatives,
    retained_edges_checked:edgesChecked,transition_enumeration_runs:0,trajectory_search_runs:0,
    scope:"Only saved complete DAG layers; every retained reachable mask; physical even/odd centres after all fixed prefixes are consumed; no all-width or actual-196 claim.",
    elapsed_ms:Date.now()-started};
}

const digest = bytes => createHash("sha256").update(bytes).digest("hex");
export function runSavedInputs(repositoryRoot, outputDirectory) {
  const manifestPath = path.join(repositoryRoot, "calculation/direct196_odd_overflow_5c8c/masked_centre_completion/input_manifest.json");
  const manifest = JSON.parse(fs.readFileSync(manifestPath, "utf8"));
  const readPinned = pin => {
    const bytes = fs.readFileSync(path.join(repositoryRoot, pin.path));
    if (bytes.length !== pin.bytes || digest(bytes) !== pin.sha256) throw new Error("Input integrity mismatch: "+pin.path);
    return JSON.parse(bytes.toString("utf8"));
  };
  const original = readPinned(manifest.original_m6);
  fs.mkdirSync(outputDirectory, { recursive: true });
  for (const pin of manifest.inputs) {
    const data = readPinned(pin);
    if (data.m !== pin.m || data.b !== pin.b) throw new Error("Case binding mismatch");
    if (pin.m === 6) {
      if (JSON.stringify(original.growth) !== JSON.stringify(data.growth) ||
          JSON.stringify(original.fixed) !== JSON.stringify(data.fixed) ||
          original.stages.some((s,i)=>JSON.stringify(s)!==JSON.stringify(data.stages[i])))
        throw new Error("The original twelve layers were changed");
    }
    const result = analyseSavedMaskedCentres(data, { deadlineMs: 20000 });
    fs.writeFileSync(path.join(outputDirectory, "result_m"+pin.m+"_b"+pin.b+".json"), JSON.stringify(result,null,2)+"\n");
    console.log(JSON.stringify({m:pin.m,b:pin.b,full_mask_completion_count:result.full_mask_completion_count,
      validated:result.validated_completion_path_count,retained_edges_checked:result.retained_edges_checked}));
  }
}
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  if (process.argv.length !== 4) throw new Error("Usage: node analyse_saved_masked_centres.mjs REPOSITORY_ROOT OUTPUT_DIRECTORY");
  runSavedInputs(path.resolve(process.argv[2]), path.resolve(process.argv[3]));
}
