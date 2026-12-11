// The key to a paper's topic colours, under its contents: each family by name, with a swatch
// and name for each of its topics. The colours are the edition's own (app/topics.ts).

import type { EditionTopics } from "../app/edition";

export function TopicKey({ topics }: { topics: EditionTopics }) {
  const byId = new Map(topics.topics.map((t) => [t.id, t]));
  return (
    <section className="topic-key" aria-label="Topic colours">
      <ul className="topic-key__families">
        {topics.families.map((family) => (
          <li key={family.id} className="topic-key__family">
            <span className="topic-key__family-name">{family.name}</span>
            <ul className="topic-key__topics">
              {family.topics.map((id) => {
                const t = byId.get(id);
                if (!t) return null;
                const where = t.sections.filter((s) => s !== "1").map((s) => `§${s}`).join(", ");
                return (
                  <li key={id} className="topic-key__topic" data-tone={t.index} title={where ? `${t.name}: ${where}` : t.name}>
                    <span className="topic-key__swatch" aria-hidden="true" />
                    {t.name}
                  </li>
                );
              })}
            </ul>
          </li>
        ))}
      </ul>
    </section>
  );
}
