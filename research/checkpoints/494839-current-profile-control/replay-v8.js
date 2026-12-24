#!/usr/bin/env node
'use strict';
// Optional Node replay of the recorded offline V8 execution.
const fs=require('fs'),path=require('path'),assert=require('node:assert/strict'),crypto=require('crypto');
const {runInReadOnlyV8}=require('./v8-control-adapter.js');
const repo=path.resolve(__dirname,'../../..'),meta=JSON.parse(fs.readFileSync(path.join(__dirname,'INPUTS.json'),'utf8'));
const files={};
for(const f of meta.files)files['/repo/'+f.path]=fs.readFileSync(path.join(repo,f.path),'utf8');
const rel='research/checkpoints/494839-current-profile-control';
for(const name of ['INPUTS.json','PrefixWindow45.lean.txt','control.js'])files['/repo/'+rel+'/'+name]=fs.readFileSync(path.join(__dirname,name),'utf8');
const result=runInReadOnlyV8({files}),sha=x=>crypto.createHash('sha256').update(x).digest('hex');
for(const [name,content] of Object.entries(result.outputs)){
 const local=path.join(repo,name.slice('/repo/'.length));
 assert.equal(sha(content),sha(fs.readFileSync(local)),'Recorded result mismatch: '+name);
}
assert.equal(result.unchangedInputStrings,true);
console.log(JSON.stringify({status:'PASS',outputs:Object.keys(result.outputs).length,modelSHA256:result.receipt.currentInput.modelSHA256,cases:result.receipt.cases.map(c=>({name:c.name,total:c.total,contradiction:c.contradiction}))}));
