#!/usr/bin/env node
// A paper's topic colours, computed once while the paper is built (tools/paper.py runs this).
// Reads {topics, families, phrases} as JSON on stdin and writes the palette as JSON: each
// family's hue and each topic's light and dark colour, with the floors the colours clear.
// The arithmetic is Lean Exposition's (tools/palette.ts), so every reader's topics are coloured
// by one computed rule: families get evenly spaced hues, topics shades of their family's hue.
import { palette, relatedness, type FamilyIn, type PhraseIn, type TopicIn } from "./palette.ts";

const chunks: Buffer[] = [];
for await (const chunk of process.stdin) chunks.push(chunk as Buffer);
const input = JSON.parse(Buffer.concat(chunks).toString("utf8")) as { topics: TopicIn[]; families?: FamilyIn[]; phrases: PhraseIn[] };
const related = relatedness(input.topics.map((t) => t.id), input.phrases);
const p = palette({ topics: input.topics, families: input.families, related });
process.stdout.write(JSON.stringify(p) + "\n");
