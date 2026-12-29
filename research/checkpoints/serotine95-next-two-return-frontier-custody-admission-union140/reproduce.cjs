"use strict";
const fs=require("fs"),path=require("path"),cp=require("child_process");
const {H}=require("./hash_runtime.cjs");
const {check}=require("./check_admission.cjs");
const manifest=JSON.parse(fs.readFileSync(path.join(__dirname,"REFERENCES.json"),"utf8"));
const git=JSON.parse(fs.readFileSync(path.join(__dirname,"ACTUAL_GIT_AUTHORITY.json"),"utf8"));
const files={};
for(const r of manifest.references){
 if(!/^[0-9a-f]{40}$/.test(r.commit)||r.path.endsWith(".olean")||r.path.split("/").includes(".."))throw Error("Invalid ordinary reference");
 files[r.key]=cp.execFileSync("git",["show",r.commit+":"+r.path],{encoding:"utf8",maxBuffer:4*1024*1024});
}
const result=check({references:manifest.references,files,git},H);
const expected=JSON.parse(fs.readFileSync(path.join(__dirname,"CURRENT_CHECKS.json"),"utf8"));
if(JSON.stringify(result)!==JSON.stringify(expected))throw Error("Current result mismatch");
process.stdout.write(JSON.stringify({status:result.status,checks_passed:result.checks_passed,checks_failed:result.checks_failed,ordinary_references:manifest.references.length,opaque_body_reads:0})+"\n");
if(result.checks_failed)process.exitCode=1;
