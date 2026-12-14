# Hilton–Milnor

Карта формализации теоремы Хилтона — Милнора на **Lean 4**. В плане 12 узлов. Проверено в рамках проекта **0 из 12**.

[Карта узлов](#map) · [WhiteheadProject](https://github.com/Cesssna172/WhiteheadProject) · [Mathlib](https://github.com/leanprover-community/mathlib4)

Стрелки ведут от предпосылки к результату. Для компактности на схеме опущены связи, которые уже видны через промежуточные узлы.

[![Дерево доказательства](tree.svg)](#map)

<details>
<summary>Схема Mermaid</summary>

```mermaid
flowchart BT
  main["Теорема Хилтона — Милнора"]
  hall["Слова Холла"]
  hall-order["Порядок Холла"]
  hall-rec["Рекурсивное построение"]
  pointed["Гомотопии с отмеченной точкой"]
  james["Конструкция Джеймса"]
  filtration["Фильтрация Джеймса"]
  splitting["Расщепление Хилтона"]
  finite["Конечные стадии"]
  weak["Слабое произведение"]
  connectivity["Оценки связности"]
  whitehead["Критерий Уайтхеда"]
  connectivity --> main
  hall-rec --> hall
  hall-order --> hall-rec
  pointed --> james
  james --> filtration
  james --> splitting
  hall --> splitting
  splitting --> finite
  filtration --> finite
  finite --> weak
  weak --> connectivity
  connectivity --> whitehead
  style main fill:#1456a0,color:#fff,stroke:#58a6ff
  style pointed fill:#825006,color:#fff,stroke:#d29922
```

</details>

Синий узел — цель проекта. Оранжевый — частично готовая инфраструктура. Критерий Уайтхеда показан отдельной ветвью. Для его применения ещё нужно проверить гипотезы.

<a name="map"></a>

## Карта узлов

Выберите название для перехода к формулировке и зависимостям. Прочерк означает, что отдельный репозиторий пока не найден.

| Узел | Статус | Исходники |
|:---|:---|:---|
| [Теорема Хилтона — Милнора](#main) | В плане | — |
| [Слова Холла](#hall) | В плане | — |
| [Порядок Холла](#hall-order) | В плане | — |
| [Рекурсивное построение](#hall-rec) | В плане | — |
| [Гомотопии с отмеченной точкой](#pointed) | Частично | [Mathlib](https://github.com/leanprover-community/mathlib4) · библиотека |
| [Конструкция Джеймса](#james) | В плане | — |
| [Фильтрация Джеймса](#filtration) | В плане | — |
| [Расщепление Хилтона](#splitting) | В плане | — |
| [Конечные стадии](#finite) | В плане | — |
| [Слабое произведение](#weak) | В плане | — |
| [Оценки связности](#connectivity) | В плане | — |
| [Критерий Уайтхеда](#whitehead) | В плане | [WhiteheadProject](https://github.com/Cesssna172/WhiteheadProject) |

## Задачи формализации

<a name="main"></a>

### Теорема Хилтона — Милнора

A homotopy equivalence describing the loop space of a suspension of a finite wedge as a weak product indexed by basic Hall words.

**Предпосылки** · [Слова Холла](#hall), [Гомотопии с отмеченной точкой](#pointed), [Конструкция Джеймса](#james), [Расщепление Хилтона](#splitting), [Слабое произведение](#weak), [Оценки связности](#connectivity)

- Freeze the exact theorem variant and hypotheses.
- Specify the weak-product construction and equivalence notion.

[↑ К карте](#map)

<a name="hall"></a>

### Слова Холла

Construct Hall words and establish the combinatorial properties needed to index iterated smash products.

**Предпосылки** · [Порядок Холла](#hall-order), [Рекурсивное построение](#hall-rec)

- Choose one precise Hall convention.
- Separate combinatorics from topology.

[↑ К карте](#map)

<a name="hall-order"></a>

### Порядок Холла

A well-founded order and admissibility conditions for the chosen Hall family.

**Предпосылки** · Внутри карты не указаны

- Document the selected convention and its hypotheses.

[↑ К карте](#map)

<a name="hall-rec"></a>

### Рекурсивное построение

Recursive generation and uniqueness/coverage properties for basic commutator words.

**Предпосылки** · [Порядок Холла](#hall-order)

- Consider inductive syntax trees before canonicalization.

[↑ К карте](#map)

<a name="pointed"></a>

### Гомотопии с отмеченной точкой

Audit Lean interfaces for pointed spaces/maps, homotopies, wedges, smash products, suspensions and loop spaces.

[Mathlib](https://github.com/leanprover-community/mathlib4) · [Основы теории гомотопий](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Homotopy/Basic.lean). Требуется проверить совместимость с отмеченными точками.

**Предпосылки** · Внутри карты не указаны

- Mathlib infrastructure needs a careful audit.
- Reuse existing Mathlib definitions when semantics match.

[↑ К карте](#map)

<a name="james"></a>

### Конструкция Джеймса

Define the James reduced product and prove the relevant equivalence with a loop space of a suspension.

**Предпосылки** · [Гомотопии с отмеченной точкой](#pointed)

- Fix the exact theorem and hypotheses.

[↑ К карте](#map)

<a name="filtration"></a>

### Фильтрация Джеймса

Build the word-length filtration and identify successive quotients with smash powers under explicit hypotheses.

**Предпосылки** · [Конструкция Джеймса](#james)

- Treat filtration quotients as separate milestones.

[↑ К карте](#map)

<a name="splitting"></a>

### Расщепление Хилтона

Prove the splitting used to construct the finite-stage Hilton–Milnor decomposition.

**Предпосылки** · [Гомотопии с отмеченной точкой](#pointed), [Конструкция Джеймса](#james), [Слова Холла](#hall)

- Distinguish classical finite Hilton–Milnor from stronger generalized splitting statements.

[↑ К карте](#map)

<a name="finite"></a>

### Конечные стадии

Construct compatible equivalences at finite stages, indexed by bounded Hall-word length.

**Предпосылки** · [Расщепление Хилтона](#splitting), [Слова Холла](#hall), [Фильтрация Джеймса](#filtration)

- Compatibility maps are essential; isolated stagewise equivalences are insufficient.

[↑ К карте](#map)

<a name="weak"></a>

### Слабое произведение

Define the weak product in the chosen setting and relate it to compatible finite-stage data.

**Предпосылки** · [Конечные стадии](#finite)

- Specify the topology or categorical encoding.

[↑ К карте](#map)

<a name="connectivity"></a>

### Оценки связности

Establish connectivity bounds that justify stabilization and the final equivalence.

**Предпосылки** · [Гомотопии с отмеченной точкой](#pointed), [Конечные стадии](#finite), [Слабое произведение](#weak)

- Fix connectivity indexing conventions.

[↑ К карте](#map)

<a name="whitehead"></a>

### Критерий Уайтхеда

Apply the appropriate Whitehead theorem or equivalence criterion in the chosen category.

[WhiteheadProject](https://github.com/Cesssna172/WhiteheadProject) · [Whitehead.whitehead](https://github.com/Cesssna172/WhiteheadProject/blob/main/Whitehead/Theorem.lean) — кандидат для случая CW-комплексов.

**Предпосылки** · [Оценки связности](#connectivity)

- The applicable theorem depends on the category and hypotheses.

[↑ К карте](#map)

## Проверка доказательств

Для статуса **Verified in Lean** нужны ссылка на конкретный коммит, успешная сборка соответствующей декларации, проверка аксиом и сверка гипотез с задачей узла. Ссылка на исходники сама по себе этого не подтверждает.
