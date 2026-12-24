#!/usr/bin/env node
'use strict';
// Read-only extraction of the already computed row239 product certificate.
// No new support computation or producer step.
const fs=require('fs'),path=require('path'),assert=require('assert');
const {P,state,table,sha,unchanged}=require('./audit.js');
const input=state.stack.at(-1).domains,record=JSON.parse(fs.readFileSync(path.join(__dirname,'results_joint44/cursor/joint-support.json'),'utf8'));
const row=record.rows.find(r=>r.t===239);assert(row&&row.status==='consistent');
const map=P.stripMaps[239],frame=state.stack.at(-1),changed=new Map(record.changes.map(x=>[x.variable,x.next]));
const remaining=frame.values.slice(frame.next),newMask=changed.get(frame.v)||input[frame.v];
const certificate={
  status:'COMPUTATIONAL_APPLICATION_CERTIFICATE; LEAN_PRODUCT_BINDING_PENDING',
  sourceRow:239,targetRow:0,width:23,clock:0,moving:false,prescribedSourceCharge:table.odd_width[239],
  originalCursorDomainSha256:sha(Buffer.from(JSON.stringify(input))),
  tupleFields:['q','lowBefore','lowDigit','lowAfter','highInward','highDigit','highOutward','targetCoefficient'],
  physicalState:'left=lowBefore+2*highOutward; right=lowAfter+2*highInward',
  productState:'physical+4*prefixResidue',startResidue:0,endResidue:table.odd_width[239],
  cells:map.cells.map((ids,i)=>({i,ids,names:ids.map(v=>P.names[v]),inputMasks:ids.map(v=>input[v]),supportedMasks:row.supports[i]})),
  forwardHex:row.forwardHex,backwardHex:row.backwardHex,
  directChanges:record.changes,
  savedTopFrame:{variable:frame.v,name:P.names[frame.v],next:frame.next,values:frame.values,
    remainingAlternativesBefore:remaining,remainingAlternativesAfter:remaining.filter(v=>newMask&(1<<v)),
    removedUntriedAlternatives:remaining.filter(v=>!(newMask&(1<<v)))},
  caveat:'The frame includes its original complete domain and next index; no alternative was selected, advanced, or written back.'
};
unchanged();
fs.writeFileSync(path.join(__dirname,'results_joint44/row239-certificate.json'),JSON.stringify(certificate,null,2)+'\n');
console.log(JSON.stringify({status:certificate.status,removedUntriedAlternatives:certificate.savedTopFrame.removedUntriedAlternatives}));
