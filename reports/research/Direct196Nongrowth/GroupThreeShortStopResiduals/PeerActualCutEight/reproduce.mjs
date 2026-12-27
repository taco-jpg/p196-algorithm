import fs from 'node:fs';
import crypto from 'node:crypto';
const [inputPath,checkerPath,reportPath,replayPath]=process.argv.slice(2);
if(!replayPath)throw new Error('Usage: node reproduce.mjs INPUTS.json review_cut_eight_actual_bounds.js REPORT.json REPLAY.json');
const input=fs.readFileSync(inputPath,'utf8'),code=fs.readFileSync(checkerPath,'utf8'),expected=fs.readFileSync(reportPath,'utf8');
const actual=new Function(code+'\nreturn reviewCutEightActualBounds;')()(input);
if(actual!==expected)throw new Error('Complete report mismatch');
fs.writeFileSync(replayPath,actual);
process.stdout.write(JSON.stringify({status:'PASS_WHOLE_REPORT_EXACT',bytes:Buffer.byteLength(actual),sha256:crypto.createHash('sha256').update(actual,'utf8').digest('hex'),checks:JSON.parse(actual).checks_passed,findings:JSON.parse(actual).findings_count,native:0})+'\n');
