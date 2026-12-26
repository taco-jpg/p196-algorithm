import fs from "node:fs";
import {verifyOneTenZeroControlledReturn} from "./verify_source.mjs";
const input=JSON.parse(fs.readFileSync(new URL("./VERIFY_INPUTS.json",import.meta.url),"utf8"));
const report=verifyOneTenZeroControlledReturn(input);
if(report.status!=="PASS_STATIC_SOURCE_ONLY")throw Error(JSON.stringify(report.failed));
process.stdout.write(JSON.stringify(report,null,2)+"\n");
