# Теорема Хилтона — Милнора

План формализации на **Lean 4 / Mathlib** · 6 разделов · 57 этапов

[Открыть схему в полном размере](https://raw.githubusercontent.com/Cesssna172/Hilton-Milnor/main/proof-tree.svg) · [Указатель этапов](#index) · [Исходники](#sources)

![Дерево доказательства теоремы Хилтона — Милнора](proof-tree.svg)

<details>
<summary>Схема Mermaid</summary>

```mermaid
flowchart TB
    HM["ТЕОРЕМА ХИЛТОНА — МИЛНОРА"]
    HM --> H["I. КОМБИНАТОРИКА СЛОВ ХОЛЛА"]
    HM --> T["II. ЗАОСТРЁННАЯ ТОПОЛОГИЯ"]
    HM --> S["III. ФУНДАМЕНТАЛЬНЫЕ РАСЩЕПЛЕНИЯ"]
    HM --> L["IV. ХОЛЛ-ФИЛЬТРАЦИЯ И ИТЕРАЦИЯ"]
    HM --> W["V. СЛАБОЕ ПРОИЗВЕДЕНИЕ"]
    HM --> C["VI. СВЯЗНОСТЬ И УАЙТХЕД"]
    H --> H1["Формальные скобочные слова"]
    H1 --> H2["Длина и число генераторов"]
    H2 --> H3["Операция ad и её итерации"]
    H3 --> H4["Порядок на Hall words"]
    H4 --> H5["Рекурсивные множества L₀, L₁, ..."]
    H5 --> H6["Минимальные элементы xᵣ"]
    H6 --> H7["Уникальное представление элементов слоёв"]
    H7 --> H8["Счётность и исчерпывание всех Hall words"]
    H8 --> H9["Длина xᵣ стремится к бесконечности"]
    T --> T1["Based spaces и базовые точки"]
    T1 --> T2["Based continuous maps"]
    T2 --> T3["Based homotopies"]
    T3 --> T4["Based homotopy equivalences"]
    T4 --> T5["Букет и его универсальное свойство"]
    T5 --> T6["Smash product"]
    T6 --> T7["Half-smash product"]
    T7 --> T8["Reduced suspension"]
    T8 --> T9["Loop space"]
    T9 --> T10["Функториальность и естественность операций"]
    T10 --> T11["Homotopy pushouts и homotopy fibers"]
    T11 --> T12["Универсальность гомотопических pushouts"]
    T12 --> T13["Расщепление split fiber sequences"]
    S --> S1["Леммы о cofiber и fiber"]
    S1 --> S2["Расщепление Ω(X ∨ Y)"]
    S --> S3["Эквивалентность Σ(X ⋉ Y)"]
    S2 --> S4["Fundamental Hilton splitting"]
    S3 --> S4
    S --> S5["James construction"]
    S5 --> S6["James filtration"]
    S6 --> S7["Фактор Jₖ/Jₖ₋₁ ≃ X^∧k"]
    S7 --> S8["James splitting"]
    S4 --> S9["Binary Hilton splitting"]
    S8 --> S9
    H9 --> L1["Hall words как индексы пространств"]
    T6 --> L1
    L1 --> L2["Пространство w(X₁,...,Xₙ)"]
    L2 --> L3["Rᵣ = ⋁ w(X₁,...,Xₙ), w ∈ Lᵣ"]
    H7 --> L3
    L3 --> L4["Разложение Rᵣ₋₁ по выбранному xᵣ"]
    L4 --> L5["Идентификация Hall-рекурсии со smash"]
    L5 --> L6["φᵣ : JXᵣ × JRᵣ ≃ JRᵣ₋₁"]
    S9 --> L6
    L6 --> L7["Конечные последовательные расщепления"]
    L7 --> L8["Совместимость диаграмм и отображений"]
    W --> W1["Конечные произведения Pᵣ"]
    W1 --> W2["Переход Pᵣ → Pᵣ₊₁"]
    W2 --> W3["Sequential colimit"]
    W3 --> W4["Weak product"]
    L8 --> W5["Отображения конечных стадий"]
    W4 --> W6["Индуцированное отображение h"]
    W5 --> W6
    C --> C1["Определение n-связности объектов"]
    C1 --> C2["Определение n-связности отображений"]
    C2 --> C3["Связность smash products"]
    C3 --> C4["Связность ΩΣX"]
    C4 --> C5["Связность букетов и weak products"]
    H9 --> C6["Неограниченный рост весов"]
    C5 --> C7["Оценки связности конечных стадий"]
    C6 --> C7
    C7 --> C8["Связность стремится к бесконечности"]
    C8 --> C9["Связность отображения на colimit"]
    W6 --> C9
    C9 --> C10["Слабая гомотопическая эквивалентность"]
    C10 --> C11["Теорема Уайтхеда"]
    C11 --> C12["Гомотопическая эквивалентность"]
```

</details>

<a name="index"></a>

## Указатель этапов

[H](#section-H) · [T](#section-T) · [S](#section-S) · [L](#section-L) · [W](#section-W) · [C](#section-C)

Цвет обозначает раздел. Стрелки показывают связи по плану формализации. Статус проверки в Lean по этой схеме не присваивается.

<a name="section-H"></a>

### I. КОМБИНАТОРИКА СЛОВ ХОЛЛА

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-H1"></a>H1 | Формальные скобочные слова | [H](#section-H) |
| <a name="step-H2"></a>H2 | Длина и число генераторов | [H1](#step-H1) |
| <a name="step-H3"></a>H3 | Операция ad и её итерации | [H2](#step-H2) |
| <a name="step-H4"></a>H4 | Порядок на Hall words | [H3](#step-H3) |
| <a name="step-H5"></a>H5 | Рекурсивные множества L₀, L₁, ... | [H4](#step-H4) |
| <a name="step-H6"></a>H6 | Минимальные элементы xᵣ | [H5](#step-H5) |
| <a name="step-H7"></a>H7 | Уникальное представление элементов слоёв | [H6](#step-H6) |
| <a name="step-H8"></a>H8 | Счётность и исчерпывание всех Hall words | [H7](#step-H7) |
| <a name="step-H9"></a>H9 | Длина xᵣ стремится к бесконечности | [H8](#step-H8) |

<a name="section-T"></a>

### II. ЗАОСТРЁННАЯ ТОПОЛОГИЯ

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-T1"></a>T1 | Based spaces и базовые точки | [T](#section-T) |
| <a name="step-T2"></a>T2 | Based continuous maps | [T1](#step-T1) |
| <a name="step-T3"></a>T3 | Based homotopies | [T2](#step-T2) |
| <a name="step-T4"></a>T4 | Based homotopy equivalences | [T3](#step-T3) |
| <a name="step-T5"></a>T5 | Букет и его универсальное свойство | [T4](#step-T4) |
| <a name="step-T6"></a>T6 | Smash product | [T5](#step-T5) |
| <a name="step-T7"></a>T7 | Half-smash product | [T6](#step-T6) |
| <a name="step-T8"></a>T8 | Reduced suspension | [T7](#step-T7) |
| <a name="step-T9"></a>T9 | Loop space | [T8](#step-T8) |
| <a name="step-T10"></a>T10 | Функториальность и естественность операций | [T9](#step-T9) |
| <a name="step-T11"></a>T11 | Homotopy pushouts и homotopy fibers | [T10](#step-T10) |
| <a name="step-T12"></a>T12 | Универсальность гомотопических pushouts | [T11](#step-T11) |
| <a name="step-T13"></a>T13 | Расщепление split fiber sequences | [T12](#step-T12) |

<a name="section-S"></a>

### III. ФУНДАМЕНТАЛЬНЫЕ РАСЩЕПЛЕНИЯ

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-S1"></a>S1 | Леммы о cofiber и fiber | [S](#section-S) |
| <a name="step-S2"></a>S2 | Расщепление Ω(X ∨ Y) | [S1](#step-S1) |
| <a name="step-S3"></a>S3 | Эквивалентность Σ(X ⋉ Y) | [S](#section-S) |
| <a name="step-S4"></a>S4 | Fundamental Hilton splitting | [S2](#step-S2), [S3](#step-S3) |
| <a name="step-S5"></a>S5 | James construction | [S](#section-S) |
| <a name="step-S6"></a>S6 | James filtration | [S5](#step-S5) |
| <a name="step-S7"></a>S7 | Фактор Jₖ/Jₖ₋₁ ≃ X^∧k | [S6](#step-S6) |
| <a name="step-S8"></a>S8 | James splitting | [S7](#step-S7) |
| <a name="step-S9"></a>S9 | Binary Hilton splitting | [S4](#step-S4), [S8](#step-S8) |

<a name="section-L"></a>

### IV. ХОЛЛ-ФИЛЬТРАЦИЯ И ИТЕРАЦИЯ

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-L1"></a>L1 | Hall words как индексы пространств | [H9](#step-H9), [T6](#step-T6) |
| <a name="step-L2"></a>L2 | Пространство w(X₁,...,Xₙ) | [L1](#step-L1) |
| <a name="step-L3"></a>L3 | Rᵣ = ⋁ w(X₁,...,Xₙ), w ∈ Lᵣ | [L2](#step-L2), [H7](#step-H7) |
| <a name="step-L4"></a>L4 | Разложение Rᵣ₋₁ по выбранному xᵣ | [L3](#step-L3) |
| <a name="step-L5"></a>L5 | Идентификация Hall-рекурсии со smash | [L4](#step-L4) |
| <a name="step-L6"></a>L6 | φᵣ : JXᵣ × JRᵣ ≃ JRᵣ₋₁ | [L5](#step-L5), [S9](#step-S9) |
| <a name="step-L7"></a>L7 | Конечные последовательные расщепления | [L6](#step-L6) |
| <a name="step-L8"></a>L8 | Совместимость диаграмм и отображений | [L7](#step-L7) |

<a name="section-W"></a>

### V. СЛАБОЕ ПРОИЗВЕДЕНИЕ

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-W1"></a>W1 | Конечные произведения Pᵣ | [W](#section-W) |
| <a name="step-W2"></a>W2 | Переход Pᵣ → Pᵣ₊₁ | [W1](#step-W1) |
| <a name="step-W3"></a>W3 | Sequential colimit | [W2](#step-W2) |
| <a name="step-W4"></a>W4 | Weak product | [W3](#step-W3) |
| <a name="step-W5"></a>W5 | Отображения конечных стадий | [L8](#step-L8) |
| <a name="step-W6"></a>W6 | Индуцированное отображение h | [W4](#step-W4), [W5](#step-W5) |

<a name="section-C"></a>

### VI. СВЯЗНОСТЬ И УАЙТХЕД

| Код | Этап | Входящие связи |
|---|---|---|
| <a name="step-C1"></a>C1 | Определение n-связности объектов | [C](#section-C) |
| <a name="step-C2"></a>C2 | Определение n-связности отображений | [C1](#step-C1) |
| <a name="step-C3"></a>C3 | Связность smash products | [C2](#step-C2) |
| <a name="step-C4"></a>C4 | Связность ΩΣX | [C3](#step-C3) |
| <a name="step-C5"></a>C5 | Связность букетов и weak products | [C4](#step-C4) |
| <a name="step-C6"></a>C6 | Неограниченный рост весов | [H9](#step-H9) |
| <a name="step-C7"></a>C7 | Оценки связности конечных стадий | [C5](#step-C5), [C6](#step-C6) |
| <a name="step-C8"></a>C8 | Связность стремится к бесконечности | [C7](#step-C7) |
| <a name="step-C9"></a>C9 | Связность отображения на colimit | [C8](#step-C8), [W6](#step-W6) |
| <a name="step-C10"></a>C10 | Слабая гомотопическая эквивалентность | [C9](#step-C9) |
| <a name="step-C11"></a>C11 | Теорема Уайтхеда | [C10](#step-C10) |
| <a name="step-C12"></a>C12 | Гомотопическая эквивалентность | [C11](#step-C11) |

<a name="sources"></a>

## Исходники

- [T3](#step-T3) · [Mathlib](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Topology/Homotopy/Basic.lean) — базовые определения гомотопий. Сохранение отмеченной точки требует отдельной проверки.
- [C11](#step-C11) · [WhiteheadProject](https://github.com/Cesssna172/WhiteheadProject/blob/main/Whitehead/Theorem.lean) — теорема Уайтхеда для CW-комплексов. Применимость к объектам этой схемы ещё нужно проверить.
